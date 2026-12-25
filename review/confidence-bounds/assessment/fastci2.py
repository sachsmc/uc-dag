# Two search trees that share their results: one branches on the Z types, one on the Y types.
# The outer bound is the better of the two trees; attained effects are shared.
import time, heapq, numpy as np
from fastci import UC, order
class Tree:
    def __init__(self, m, side, tol, ban=()):
        self.m, self.side, self.tol = m, side, tol; m.sgn = side
        for j in np.where(m.cost)[0]: m.h.changeColCost(int(j), -side * m.cost[j])
        b = np.array([[0.0, 1.0]] * m.A)
        for i in ban: b[i] = 0
        v, s, ok = m.solve(b, 60, tol); self.k = 0; self.closed = -np.inf; self.heap = [] if v is None else [(-v, 0, b, s)]; self.empty = v is None
    def ub(self): return max(self.closed, -self.heap[0][0] if self.heap else -np.inf)
    def step(self, inc, gap):
        """Expand one node; returns the solution at the node for the shared incumbent search."""
        m = self.m; nv, _, box, s = heapq.heappop(self.heap)
        if s is None: i = int(np.argmax(box[:, 1] - box[:, 0])); t = box[i].mean()
        else:
            a = s[m.ac]; b = s[m.bc]; M = (s[:m.W] + s[m.W:2 * m.W]).reshape(m.A, m.B); e = np.abs(M - np.outer(a, b)).sum(1); e[box[:, 1] - box[:, 0] < 1e-9] = -1
            i = int(np.argmax(e)); wd = box[i, 1] - box[i, 0]; t = float(np.clip(a[i], box[i, 0] + .15 * wd, box[i, 1] - .15 * wd))
        for q in (0, 1):
            nb = box.copy(); nb[i, 1 - q] = t
            if nb[:, 0].sum() > 1 + 1e-12 or nb[:, 1].sum() < 1 - 1e-12: continue
            v, sn, ok = m.solve(nb, 2, self.tol)
            if v is None: continue
            v = min(v, -nv)
            if v <= inc + gap: self.closed = max(self.closed, v); continue
            self.k += 1; heapq.heappush(self.heap, (-v, self.k, nb, sn))
class CI:
    def __init__(self, counts, crit, fixed=None, erange=None):
        c = order(counts); f = None if fixed is None else order(fixed)
        self.my = UC(c, crit, fixed=f, erange=erange); self.mz = UC(c.transpose(0, 2, 1), crit, on="z", erange=erange, fixed=None if f is None else f.transpose(0, 2, 1))
    def bound(self, side, gap=1e-3, tol=.02, max_nodes=2000, target=None, first=False):
        """target: stop as soon as it is known whether an effect at least as extreme as target is in the set."""
        t0 = time.time(); l0 = self.my.lps + self.mz.lps; T = [Tree(self.my, side, tol), Tree(self.mz, side, tol)]; inc, wit = -np.inf, None
        if T[0].empty or T[1].empty: return dict(outer=None, inner=None, nodes=0, lps=self.my.lps + self.mz.lps - l0, complete=True, sec=time.time() - t0)
        def attain(a):                                        # best effect with the Z-type shares fixed at a: a plain LP
            nonlocal inc, wit
            a = np.maximum(a, 0); a = a / a.sum(); v, s, ok = self.my.solve(np.c_[a, a], 40, tol)
            if v is not None and s is not None and ok and v > inc: inc, wit = v, (a, s[self.my.bc], s[self.my.pc])
        nodes = 0; stop = False
        while True:
            for q, t in enumerate(T):
                ub = min(x.ub() for x in T)
                stop = ub <= inc + gap or nodes >= max_nodes or any(not x.heap for x in T) or (first and np.isfinite(inc)) or (target is not None and (inc >= side * target or ub < side * target))
                if stop: break
                s = t.heap[0][3]
                if s is not None: attain(s[t.m.ac] if q == 0 else s[t.m.bc])
                if t.heap[0][0] * -1 > inc + gap: t.step(inc, gap); nodes += 1
                else: t.closed = max(t.closed, -t.heap[0][0]); t.heap = []
            if stop: break
        ub = max(min(x.ub() for x in T), inc)
        if ub == -np.inf: return dict(outer=None, inner=None, nodes=nodes, lps=self.my.lps + self.mz.lps - l0, complete=True, sec=time.time() - t0)   # every box excluded
        return dict(outer=side * ub, inner=side * inc if np.isfinite(inc) else None, nodes=nodes, lps=self.my.lps + self.mz.lps - l0, complete=ub <= inc + gap + 1e-12, sec=time.time() - t0, witness=wit)
if __name__ == "__main__":
    from exp1 import C, L
    X = {2: [61, 319, 56, 87, 28, 40, 343, 66], 3: [0, 0, 200, 0, 272, 0, 366, 162], 4: [0, 2, 43, 37, 6, 497, 79, 336], 7: [245, 8, 102, 19, 68, 334, 104, 120], 10: [290, 6, 540, 5, 27, 7, 88, 37]}
    J = [(f"case {k}", x, C) for k, x in X.items()] + [(f"{l} n={n}", np.array(L[l]) * n, C) for l, n in (("pStar", 200), ("pStar", 1000), ("two_int", 200), ("two_int", 1000), ("two_int", 10000), ("uc_not_iv", 200), ("uc_not_iv", 1000), ("vitA", 23682), ("p4545", 1000))]
    for nm, x, c in J:
        a = CI(x, c); r = [a.bound(-1), a.bound(1)]; print(f"{nm:18s}", "  ".join(f"[{z['outer']:.4f} / {z['inner']:.4f}] nodes {z['nodes']:4d} {z['sec']:.2f}s{'' if z['complete'] else ' UNFINISHED'}" for z in r), flush=True)
    a = CI(np.ones(8), 0, fixed=L["uc_not_iv"]); print("uc_not_iv known p", [(round(z["outer"], 4), z["nodes"], round(z["sec"], 2)) for z in (a.bound(-1), a.bound(1))])
