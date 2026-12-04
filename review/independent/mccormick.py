"""Independent global (spatial B&B, McCormick) decision procedure for binary UC membership.

Variables: alpha[4], beta[4] (response-type distributions for Z and Y), M[16] relaxing
alpha_i*beta_j, w0[16] (mass sent to x=0), e+/e-[8] residual slacks.
The model uses direct transport constraints independent of the R cut tables.
Pruning uses floating-point LP decisions. Acceptance uses the residual of an
explicit repaired transport plan.
"""
import numpy as np, csv, sys, time, heapq
from scipy.optimize import linprog

TYPES = [(0, 0), (1, 0), (0, 1), (1, 1)]  # (r(0), r(1))
CELLS = [(x, y, z) for z in (0, 1) for y in (0, 1) for x in (0, 1)]  # R order 1+x+2y+4z
NV = 56
iA = lambda i: i
iB = lambda j: 4 + j
iM = lambda i, j: 8 + 4 * i + j
iW = lambda i, j: 24 + 4 * i + j

def load(path):
    out = {}
    with open(path) as f:
        r = csv.reader(f); next(r)
        for row in r:
            out[row[0]] = np.array([float(v) for v in row[1:]])
    return out

def base_eq(p):
    rows, rhs = [], []
    r = np.zeros(NV); r[0:4] = 1; rows.append(r); rhs.append(1)
    r = np.zeros(NV); r[4:8] = 1; rows.append(r); rhs.append(1)
    for i in range(4):
        r = np.zeros(NV); r[[iM(i, j) for j in range(4)]] = 1; r[iA(i)] = -1; rows.append(r); rhs.append(0)
    for j in range(4):
        r = np.zeros(NV); r[[iM(i, j) for i in range(4)]] = 1; r[iB(j)] = -1; rows.append(r); rhs.append(0)
    for c, (x, y, z) in enumerate(CELLS):
        r = np.zeros(NV)
        for i, rz in enumerate(TYPES):
            for j, ry in enumerate(TYPES):
                if rz[x] == z and ry[x] == y:
                    if x == 0:
                        r[iW(i, j)] += 1
                    else:
                        r[iM(i, j)] += 1; r[iW(i, j)] -= 1
        r[40 + c] = 1; r[48 + c] = -1
        rows.append(r); rhs.append(p[c])
    return np.array(rows), np.array(rhs)

def ub_rows(aL, aU, bL, bU):
    rows, rhs = [], []
    for i in range(4):
        for j in range(4):
            r = np.zeros(NV); r[iW(i, j)] = 1; r[iM(i, j)] = -1; rows.append(r); rhs.append(0)
            r = np.zeros(NV); r[iM(i, j)] = -1; r[iB(j)] = aL[i]; r[iA(i)] = bL[j]; rows.append(r); rhs.append(aL[i] * bL[j])
            r = np.zeros(NV); r[iM(i, j)] = -1; r[iB(j)] = aU[i]; r[iA(i)] = bU[j]; rows.append(r); rhs.append(aU[i] * bU[j])
            r = np.zeros(NV); r[iM(i, j)] = 1; r[iB(j)] = -aU[i]; r[iA(i)] = -bL[j]; rows.append(r); rhs.append(-aU[i] * bL[j])
            r = np.zeros(NV); r[iM(i, j)] = 1; r[iB(j)] = -aL[i]; r[iA(i)] = -bU[j]; rows.append(r); rhs.append(-aL[i] * bU[j])
    return np.array(rows), np.array(rhs)

COST = np.r_[np.zeros(40), np.ones(16)]

def relax(Aeq, beq, aL, aU, bL, bU, cost=COST, extra_ub=None):
    Aub, bub = ub_rows(aL, aU, bL, bU)
    if extra_ub is not None:
        Aub = np.vstack([Aub, extra_ub[0]]); bub = np.r_[bub, extra_ub[1]]
    bounds = [(aL[i], aU[i]) for i in range(4)] + [(bL[j], bU[j]) for j in range(4)] + [(0, None)] * 48
    res = linprog(cost, A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq, bounds=bounds, method="highs")
    return res

def exact_resid(p, alpha, beta):
    """Reconstruct a transport plan with fixed M and measure its L1 residual."""
    alpha = np.clip(alpha, 0, None); alpha /= alpha.sum()
    beta = np.clip(beta, 0, None); beta /= beta.sum()
    Aeq, beq = base_eq(p)
    lo = np.zeros(NV); hi = np.full(NV, np.inf)
    lo[0:4] = hi[0:4] = alpha; lo[4:8] = hi[4:8] = beta
    for i in range(4):
        for j in range(4):
            lo[iM(i, j)] = hi[iM(i, j)] = alpha[i] * beta[j]
            hi[iW(i, j)] = alpha[i] * beta[j]
    res = linprog(COST, A_eq=Aeq, b_eq=beq, bounds=list(zip(lo, hi)), method="highs")
    if res.status != 0:
        return np.inf
    mass = np.outer(alpha, beta).ravel()
    w0 = np.clip(res.x[24:40], 0, mass)
    p_hat = Aeq[10:18, 8:40] @ np.r_[mass, w0]
    return np.abs(p_hat - p).sum()

def polish(p, alpha, beta, iters=30):
    """Alternating exact LPs: fix beta -> best alpha, fix alpha -> best beta."""
    best = (exact_resid(p, alpha, beta), alpha, beta)
    for _ in range(iters):
        for which in (0, 1):
            Aeq, beq = base_eq(p)
            fixed = beta if which == 0 else alpha
            # linearize: M_ij = alpha_i * beta_j with one side fixed
            A2 = Aeq.copy(); rows = []
            for i in range(4):
                for j in range(4):
                    r = np.zeros(NV); r[iM(i, j)] = 1
                    if which == 0: r[iA(i)] = -fixed[j]
                    else: r[iB(j)] = -fixed[i]
                    rows.append(r)
            A2 = np.vstack([A2, rows]); b2 = np.r_[beq, np.zeros(16)]
            Aub = np.zeros((16, NV)); 
            for i in range(4):
                for j in range(4):
                    Aub[4 * i + j, iW(i, j)] = 1; Aub[4 * i + j, iM(i, j)] = -1
            bounds = [(0, None)] * NV
            if which == 0:
                for j in range(4): bounds[iB(j)] = (fixed[j], fixed[j])
            else:
                for i in range(4): bounds[iA(i)] = (fixed[i], fixed[i])
            res = linprog(COST, A_ub=Aub, b_ub=np.zeros(16), A_eq=A2, b_eq=b2, bounds=bounds, method="highs")
            if res.status != 0: continue
            alpha, beta = res.x[0:4], res.x[4:8]
            v = exact_resid(p, alpha, beta)
            if v < best[0]: best = (v, alpha.copy(), beta.copy())
        if best[0] < 1e-10: break
    return best

def decide(p, max_nodes=20000, tol_cert=1e-7, tol_feas=1e-10, verbose=False):
    Aeq, beq = base_eq(p)
    root = (np.zeros(4), np.ones(4), np.zeros(4), np.ones(4))
    heap = []; cnt = 0; nodes = 0
    res = relax(Aeq, beq, *root)
    if res.status == 2 or (res.status == 0 and res.fun > tol_cert):
        return ("nonmember", 0, res.fun)
    heapq.heappush(heap, (res.fun if res.status == 0 else 0, cnt, root, res.x)); cnt += 1
    best_resid = np.inf
    while heap:
        lb, _, box, x = heapq.heappop(heap)
        nodes += 1
        if nodes > max_nodes:
            return ("unknown", nodes, dict(open=len(heap) + 1, best_resid=best_resid, min_lb=lb))
        aL, aU, bL, bU = box
        i, j = np.argmax(aU - aL), np.argmax(bU - bL)
        if x is not None:
            alpha, beta = x[0:4], x[4:8]
            v = exact_resid(p, alpha, beta)
            if v > tol_feas and lb < 1e-6 and nodes % 25 == 1:
                v, alpha, beta = polish(p, alpha, beta, iters=10)
            best_resid = min(best_resid, v)
            if v <= tol_feas:
                return ("member", nodes, dict(alpha=np.round(alpha, 5), beta=np.round(beta, 5), resid=v, alpha_raw=alpha.copy(), beta_raw=beta.copy()))
            gap = np.abs(x[8:24].reshape(4, 4) - np.outer(alpha, beta))
            if gap.max() >= 1e-12:
                i, j = np.unravel_index(np.argmax(gap), gap.shape)
        if (aU[i] - aL[i]) >= (bU[j] - bL[j]):
            var, lo, hi = ("a", i, None), aL[i], aU[i]
        else:
            var, lo, hi = ("b", j, None), bL[j], bU[j]
        mid = 0.5 * (lo + hi)
        for side in (0, 1):
            nb = [b.copy() for b in box]
            k = var[1]
            if var[0] == "a":
                if side == 0: nb[1][k] = mid
                else: nb[0][k] = mid
            else:
                if side == 0: nb[3][k] = mid
                else: nb[2][k] = mid
            if nb[0].sum() > 1 + 1e-12 or nb[1].sum() < 1 - 1e-12 or nb[2].sum() > 1 + 1e-12 or nb[3].sum() < 1 - 1e-12:
                continue
            r = relax(Aeq, beq, *nb)
            if r.status == 2 or (r.status == 0 and r.fun > tol_cert):
                continue
            heapq.heappush(heap, (r.fun if r.status == 0 else lb, cnt, tuple(nb), r.x)); cnt += 1
    return ("nonmember", nodes, None)

if __name__ == "__main__":
    D = load(sys.argv[1])
    maxn = int(sys.argv[2])
    names = sys.argv[3:] if len(sys.argv) > 3 else list(D)
    for nm in names:
        t0 = time.time()
        st, nodes, info = decide(D[nm], max_nodes=maxn)
        print(f"{nm:12s} {st:10s} nodes={nodes:6d} t={time.time()-t0:7.1f}s  {info}", flush=True)
