"""Certified sharp ATE bounds for binary UC via McCormick spatial B&B.
ATE = P(Y(1)=1) - P(Y(0)=1) = beta[(0,1)] - beta[(1,0)]  (TYPES = (r(0), r(1))).
Node LP: optimize ATE over McCormick relaxation with exact transport (residual slack forced 0).
Incumbent: for fixed alpha (from node LP), optimizing ATE over beta is an exact LP.
"""
import numpy as np, sys, time, heapq
from scipy.optimize import linprog
from mccormick import TYPES, NV, iA, iB, iM, iW, base_eq, ub_rows, load

JP, JN = TYPES.index((0, 1)), TYPES.index((1, 0))

def node_lp(Aeq, beq, box, sgn):
    aL, aU, bL, bU = box
    Aub, bub = ub_rows(aL, aU, bL, bU)
    c = np.zeros(NV); c[iB(JP)] = -sgn; c[iB(JN)] = sgn          # minimize -sgn*ATE
    bounds = [(aL[i], aU[i]) for i in range(4)] + [(bL[j], bU[j]) for j in range(4)] + [(0, None)] * 32 + [(0, 0)] * 16
    r = linprog(c, A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq, bounds=bounds, method="highs")
    return (None, None) if r.status != 0 else (-r.fun, r.x)

def fixed_alpha_lp(Aeq, beq, alpha, sgn):
    """Exact: fix alpha, M_ij = alpha_i * beta_j (linear in beta), optimize ATE."""
    alpha = np.clip(alpha, 0, None); alpha = alpha / alpha.sum()
    rows = []
    for i in range(4):
        for j in range(4):
            r = np.zeros(NV); r[iM(i, j)] = 1; r[iB(j)] = -alpha[i]; rows.append(r)
    A2 = np.vstack([Aeq, rows]); b2 = np.r_[beq, np.zeros(16)]
    Aub = np.zeros((16, NV))
    for i in range(4):
        for j in range(4):
            Aub[4 * i + j, iW(i, j)] = 1; Aub[4 * i + j, iM(i, j)] = -1
    c = np.zeros(NV); c[iB(JP)] = -sgn; c[iB(JN)] = sgn
    bounds = [(alpha[i], alpha[i]) for i in range(4)] + [(0, 1)] * 4 + [(0, None)] * 32 + [(0, 0)] * 16
    r = linprog(c, A_ub=Aub, b_ub=np.zeros(16), A_eq=A2, b_eq=b2, bounds=bounds, method="highs")
    return None if r.status != 0 else (-r.fun, r.x[4:8])

def sharp(p, sgn, gap_tol=2e-4, max_nodes=30000):
    Aeq, beq = base_eq(p)
    root = (np.zeros(4), np.ones(4), np.zeros(4), np.ones(4))
    ub, x = node_lp(Aeq, beq, root, sgn)
    if ub is None: return None
    inc, inc_beta = -np.inf, None
    heap = [(-ub, 0, root, x)]; cnt = 1; nodes = 0
    while heap:
        negub, _, box, x = heapq.heappop(heap)
        if -negub <= inc + gap_tol:
            return dict(lower=inc, upper=max(inc, -negub), nodes=nodes, beta=inc_beta)
        nodes += 1
        if nodes > max_nodes:
            return dict(lower=inc, upper=-negub, nodes=nodes, beta=inc_beta, incomplete=True)
        fa = fixed_alpha_lp(Aeq, beq, x[0:4], sgn)
        if fa is not None and fa[0] > inc: inc, inc_beta = fa[0], fa[1]
        aL, aU, bL, bU = box
        alpha, beta = x[0:4], x[4:8]
        gap = np.array([[abs(x[iM(i, j)] - alpha[i] * beta[j]) for j in range(4)] for i in range(4)])
        i, j = np.unravel_index(np.argmax(gap), gap.shape)
        if gap[i, j] < 1e-12:   # relaxation exact at this node
            inc = max(inc, -negub); continue
        isA = (aU[i] - aL[i]) >= (bU[j] - bL[j])
        k = i if isA else j
        lo, hi = (aL[k], aU[k]) if isA else (bL[k], bU[k])
        mid = 0.5 * (lo + hi)
        for side in (0, 1):
            nb = [b.copy() for b in box]
            if isA: (nb[1] if side == 0 else nb[0])[k] = mid
            else:   (nb[3] if side == 0 else nb[2])[k] = mid
            if nb[0].sum() > 1 + 1e-12 or nb[1].sum() < 1 - 1e-12 or nb[2].sum() > 1 + 1e-12 or nb[3].sum() < 1 - 1e-12:
                continue
            u, xx = node_lp(Aeq, beq, tuple(nb), sgn)
            if u is not None and u > inc + gap_tol:
                heapq.heappush(heap, (-u, cnt, tuple(nb), xx)); cnt += 1
    return dict(lower=inc, upper=inc, nodes=nodes, beta=inc_beta)

if __name__ == "__main__":
    D = load(sys.argv[1])
    for nm in sys.argv[2:]:
        t0 = time.time()
        hi = sharp(D[nm], +1); lo = sharp(D[nm], -1)
        print(f"{nm:10s} ATE_max in [{hi['lower']:.4f}, {hi['upper']:.4f}]  ATE_min in [{-lo['upper']:.4f}, {-lo['lower']:.4f}]"
              f"  nodes={hi['nodes']}+{lo['nodes']} {'INCOMPLETE' if hi.get('incomplete') or lo.get('incomplete') else ''} t={time.time()-t0:.1f}s", flush=True)
