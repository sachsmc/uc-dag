# Independent fast solver for confidence sets of the average effect under the UC model (binary X; Y, Z with any number of
# levels), by the Song-Guo-Chan-Richardson recipe: optimise over all p with 2 n KL(phat || p) <= crit.
# Shares no code with the R package. Differences from the R prototype:
#   * branches on the Z-type shares alpha only: with alpha fixed the problem is a plain LP, so beta never needs a box;
#   * the likelihood region is split into one univariate convex term per cell, each enclosed by tangents;
#   * HiGHS keeps its basis between nodes.
import sys, os, time, itertools, heapq
# highspy: pip install highspy (1.16.1 was used)
import numpy as np, highspy
INF = highspy.kHighsInf

def new_highs():
    h = highspy.Highs(); h.setOptionValue("output_flag", False); h.setOptionValue("threads", 1); h.setOptionValue("presolve", "off")
    h.setOptionValue("solver", "simplex"); h.setOptionValue("primal_feasibility_tolerance", 1e-9); h.setOptionValue("dual_feasibility_tolerance", 1e-9)
    return h
def row(h, lo, up, idx, val): h.addRow(float(lo), float(up), len(idx), np.asarray(idx, np.int32), np.asarray(val, float))

class LRTerms:
    """Rows for sum_i s_i <= crit with s_i >= 2 n_i phat_i log(phat_i / p_i), cells p_i = columns pc, terms s_i = columns sc."""
    def __init__(self, h, pc, sc, counts, total, crit):
        self.h, self.pc, self.sc, self.x, self.N = h, pc, sc, np.asarray(counts, float), np.asarray(total, float)
        self.ph = self.x / self.N; self.pos = np.where(self.x > 0)[0]; self.crit = crit; self.cuts = 0
        row(h, -INF, crit, [sc[i] for i in self.pos], np.ones(len(self.pos)))
        for i in self.pos:                       # seed: tangents across the range each cell can take in the region
            for u in np.linspace(-1, 1, 7): self.tangent(i, self.ph[i] * np.exp(u * min(3, 1.5 * np.sqrt(crit / self.x[i]))))
    def tangent(self, i, m):
        a = 2 * self.x[i]; row(self.h, a * (np.log(self.ph[i] / m) + 1), INF, [self.sc[i], self.pc[i]], [1.0, a / m]); self.cuts += 1
    def refine(self, v, tol):
        """Add violated tangents; True if the region constraint holds to tol."""
        p = v[self.pc]; s = v[self.sc]; f = np.array([2 * self.x[i] * np.log(self.ph[i] / max(p[i], 1e-14)) for i in self.pos])
        if f.sum() <= self.crit + tol: return True
        for i, fi in zip(self.pos, f):
            if fi - s[i] > tol / (4 * len(self.pos)): self.tangent(i, max(p[i], self.ph[i] * 1e-4))
        return False

class UC:
    def __init__(self, counts, crit, nz=2, ny=2, effect=None, erange=None, fixed=None, on='y'):
        """counts[x, y, z]; crit = cut-off for 2 n KL. fixed = p gives the identified set at p instead of a region.
        The search branches on the types of the last index ("z"). on = "z" puts the effect on that variable instead, so passing
        counts[x, z, y] with on = "z" branches on the types of Y."""
        c = np.asarray(counts, float).reshape(2, ny, nz); n = c.sum(); self.nz, self.ny = nz, ny
        self.tz = list(itertools.product(range(nz), repeat=2)); self.ty = list(itertools.product(range(ny), repeat=2))
        A, B = len(self.tz), len(self.ty); self.A, self.B = A, B; W = A * B; self.W = W
        h = self.h = new_highs(); K = 2 * ny * nz; ncol = 2 * W + 2 * K + A + B
        self.pc = np.arange(2 * W, 2 * W + K); self.sc = self.pc + K; self.ac = np.arange(2 * W + 2 * K, 2 * W + 2 * K + A); self.bc = self.ac[-1] + 1 + np.arange(B)
        lo = np.zeros(ncol); up = np.ones(ncol); lo[self.sc] = -INF; up[self.sc] = INF
        if fixed is not None: lo[self.pc] = up[self.pc] = np.asarray(fixed, float).reshape(-1)
        h.addVars(ncol, lo, up)
        eff = (lambda r: r[1] - r[0]) if effect is None else effect
        self.cost = np.zeros(ncol); tt, self.ec = (self.ty, self.bc) if on == 'y' else (self.tz, self.ac); self.eff = np.array([eff(r) for r in tt], float); self.cost[self.ec] = self.eff
        w = lambda x, i, j: x * W + i * B + j
        row(h, 1, 1, np.arange(2 * W), np.ones(2 * W))
        for x in range(2):
            for y in range(ny):
                for z in range(nz):
                    I = [w(x, i, j) for i in range(A) for j in range(B) if self.tz[i][x] == z and self.ty[j][x] == y]
                    row(h, 0, 0, I + [self.pc[(x * ny + y) * nz + z]], [1.0] * len(I) + [-1.0])
        for i in range(A): row(h, 0, 0, [w(x, i, j) for x in (0, 1) for j in range(B)] + [self.ac[i]], [1.0] * 2 * B + [-1.0])
        for j in range(B): row(h, 0, 0, [w(x, i, j) for x in (0, 1) for i in range(A)] + [self.bc[j]], [1.0] * 2 * A + [-1.0])
        self.r0 = h.getNumRow()
        for i in range(A):
            for j in range(B):                   # aL_i beta_j <= M_ij <= aU_i beta_j
                row(h, 0, INF, [w(0, i, j), w(1, i, j), self.bc[j]], [1, 1, -1e-30]); row(h, -INF, 0, [w(0, i, j), w(1, i, j), self.bc[j]], [1, 1, -1])
        if erange is not None: row(h, erange[0], erange[1], self.ec, self.eff)
        self.cur = np.array([[0.0, 1.0]] * A); self.lr = None if fixed is not None else LRTerms(h, self.pc, self.sc, c.reshape(-1), np.full(K, n), crit)
        self.lps = 0
    def set_box(self, box):
        for i in range(self.A):
            if (box[i] != self.cur[i]).any():
                self.h.changeColBounds(int(self.ac[i]), float(box[i, 0]), float(box[i, 1]))
                for j in range(self.B):
                    r = self.r0 + 2 * (i * self.B + j); self.h.changeCoeff(r, int(self.bc[j]), -float(box[i, 0])); self.h.changeCoeff(r + 1, int(self.bc[j]), -float(box[i, 1]))
        self.cur = box.copy()
    def solve(self, box, rounds, tol):
        """Optimum of the relaxation on a box: (value, solution, region constraint met)."""
        self.set_box(box)
        for it in range(rounds + 1):
            self.h.run(); self.lps += 1; st = self.h.getModelStatus()
            if st == highspy.HighsModelStatus.kInfeasible: return None, None, True
            if st != highspy.HighsModelStatus.kOptimal:
                self.h.clearSolver(); self.h.run(); st = self.h.getModelStatus()
                if st == highspy.HighsModelStatus.kInfeasible: return None, None, True
                if st != highspy.HighsModelStatus.kOptimal: return np.inf, None, False
            v = np.array(self.h.getSolution().col_value); val = float(self.cost @ v) * self.sgn
            if self.lr is None or self.lr.refine(v, tol): return val, v, True
        return val, v, False
    def bound(self, side, gap=1e-3, max_nodes=20000, tol=1e-3, seed_alpha=(), iv=False, stop_at_first=False):
        """Largest (side=1) or smallest (side=-1) effect: dict(outer, inner, nodes, lps, complete, alpha)."""
        self.sgn = side; n0 = self.lps
        for j in np.where(self.cost)[0]: self.h.changeColCost(int(j), -side * self.cost[j])
        root = np.array([[0.0, 1.0]] * self.A)
        if iv:                                   # Z does not respond to X
            for i, t in enumerate(self.tz):
                if t[0] != t[1]: root[i] = 0.0
        inc, ia = -np.inf, None
        def attain(a):
            nonlocal inc, ia
            a = np.maximum(a, 0); a = a / a.sum(); v, s, ok = self.solve(np.c_[a, a], 40, tol)
            if v is not None and s is not None and ok and v > inc: inc, ia = v, a
        v, s, ok = self.solve(root, 60, tol)
        if v is None: return dict(outer=None, inner=None, nodes=0, lps=self.lps - n0, complete=True, alpha=None)
        for a in seed_alpha: attain(np.asarray(a, float))
        heap = [(-v, 0, root, s)]; k = 0; nodes = 0; closed = -np.inf
        while heap and -heap[0][0] > inc + gap:
            if nodes >= max_nodes: break
            nv, _, box, s = heapq.heappop(heap); nodes += 1
            if s is None: i = int(np.argmax(box[:, 1] - box[:, 0])); t = box[i].mean()
            else:
                a = s[self.ac]; b = s[self.bc]; attain(a)
                if stop_at_first and np.isfinite(inc): break
                if -nv <= inc + gap: closed = max(closed, -nv); continue
                M = (s[:self.W] + s[self.W:2 * self.W]).reshape(self.A, self.B); e = np.abs(M - np.outer(a, b)).sum(1); e[box[:, 1] - box[:, 0] < 1e-9] = -1
                i = int(np.argmax(e)); wd = box[i, 1] - box[i, 0]; t = float(np.clip(a[i], box[i, 0] + .15 * wd, box[i, 1] - .15 * wd))
            for q in (0, 1):
                nb = box.copy(); nb[i, 1 - q] = t
                if nb[:, 0].sum() > 1 + 1e-12 or nb[:, 1].sum() < 1 - 1e-12: continue
                v, sn, ok = self.solve(nb, 2, tol)
                if v is None: continue
                v = min(v, -nv)
                if v <= inc + gap: closed = max(closed, v); continue
                k += 1; heapq.heappush(heap, (-v, k, nb, sn))
        out = max(inc, closed, -heap[0][0] if heap else -np.inf)
        done = not heap or -heap[0][0] <= inc + gap
        return dict(outer=None if out == -np.inf else side * out, inner=side * inc if np.isfinite(inc) else None, nodes=nodes, lps=self.lps - n0, complete=done, alpha=ia)

def order(p): return np.asarray(p, float).reshape(2, 2, 2).transpose(2, 1, 0)     # package order (x fastest) -> [x, y, z]
def uc_ci(counts, crit, **k):
    m = UC(order(counts), crit); lo = m.bound(-1, **k); hi = m.bound(1, **k); return lo, hi
def uc_id(p, **k):
    m = UC(order(p), 0, fixed=order(p)); return m.bound(-1, **k), m.bound(1, **k)
def manski(p):
    q = order(p).sum(2); return -q[0, 1] - q[1, 0], q[0, 0] + q[1, 1]

def iv_ci(counts, crit, contrasts, fixed=False, tol=1e-6):
    """Song et al.'s IV intervals. counts[z, x, y]; contrasts = list of (x, x') for P(Y(x)=1) - P(Y(x')=1), y coded 0/1."""
    c = np.asarray(counts, float); Q, K, M = c.shape; T = list(itertools.product(range(M), repeat=K)); nT = len(T)
    h = new_highs(); nq = Q * K * nT; KC = Q * K * M; off = nq; pc = np.arange(off, off + KC); sc = pc + KC; tc = sc[-1] + 1 + np.arange(nT); ncol = nq + 2 * KC + nT
    lo = np.zeros(ncol); up = np.ones(ncol); lo[sc] = -INF; up[sc] = INF; nz = np.repeat(c.sum((1, 2)), K * M); ph = c.reshape(-1) / nz
    if fixed: lo[pc] = up[pc] = ph
    h.addVars(ncol, lo, up); q = lambda z, x, t: (z * K + x) * nT + t
    row(h, 1, 1, tc, np.ones(nT))
    for z in range(Q):
        for t in range(nT): row(h, 0, 0, [q(z, x, t) for x in range(K)] + [tc[t]], [1.0] * K + [-1.0])
        for x in range(K):
            for y in range(M):
                I = [q(z, x, t) for t in range(nT) if T[t][x] == y]; row(h, 0, 0, I + [pc[(z * K + x) * M + y]], [1.0] * len(I) + [-1.0])
    L = None if fixed else LRTerms(h, pc, sc, c.reshape(-1), nz, crit); res = []
    for a, b in contrasts:
        r = []
        for side in (-1, 1):
            cost = np.zeros(ncol); cost[tc] = [t[a] - t[b] for t in T]
            for j in tc: h.changeColCost(int(j), -side * cost[j])
            for it in range(200):
                h.run()
                if h.getModelStatus() != highspy.HighsModelStatus.kOptimal: r.append(None); break
                v = np.array(h.getSolution().col_value)
                if L is None or L.refine(v, tol): r.append(float(cost @ v)); break
            else: r.append(np.nan)
        res.append(tuple(r))
    return res
