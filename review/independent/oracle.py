"""Independent UC membership oracle for binary (X,Y,Z).

Model: p(x,y,z) = sum_{rz,ry} alpha(rz) beta(ry) q(x | rz, ry) [rz(x)=z, ry(x)=y].
For fixed beta this is an LP in (alpha, w); g(beta) = min L1 residual.
g is 1-Lipschitz in ||.||_1 on beta, so cube cells of width h in (b0,b1,b2)
(b3 = 1 - sum) satisfy g >= g(e) - 6h on cell ∩ simplex.
"""
import numpy as np, csv, sys, time
from scipy.optimize import linprog

TYPES = [(0, 0), (1, 0), (0, 1), (1, 1)]          # response (r(0), r(1))
CELLS = [(x, y, z) for z in (0, 1) for y in (0, 1) for x in (0, 1)]  # R order: 1+x+2y+4z

def load(path):
    out = {}
    with open(path) as f:
        r = csv.reader(f); next(r)
        for row in r:
            out[row[0]] = np.array([float(v) for v in row[1:]])
    return out

class Oracle:
    def __init__(self, p):
        self.p = np.asarray(p, float)
        # variable layout: alpha[4] | w[x, rz, ry] (32) | e+[8] | e-[8]
        self.na, self.nw = 4, 32
        self.nv = 4 + 32 + 16
        A = np.zeros((16 + 8 + 1, self.nv)); b = np.zeros(16 + 8 + 1)
        widx = lambda x, iz, iy: 4 + x * 16 + iz * 4 + iy
        self.coupling_rows = []
        r = 0
        for iz in range(4):
            for iy in range(4):
                A[r, widx(0, iz, iy)] = 1; A[r, widx(1, iz, iy)] = 1
                self.coupling_rows.append((r, iz, iy)); r += 1
        for c, (x, y, z) in enumerate(CELLS):
            for iz, rz in enumerate(TYPES):
                for iy, ry in enumerate(TYPES):
                    if rz[x] == z and ry[x] == y:
                        A[r, widx(x, iz, iy)] = 1
            A[r, 36 + c] = 1; A[r, 44 + c] = -1; b[r] = self.p[c]; r += 1
        A[r, 0:4] = 1; b[r] = 1
        self.A, self.b = A, b
        self.cost = np.r_[np.zeros(36), np.ones(16)]
        self.nlp = 0

    def g(self, beta):
        A = self.A.copy()
        for (r, iz, iy) in self.coupling_rows:
            A[r, iz] = -beta[iy]
        res = linprog(self.cost, A_eq=A, b_eq=self.b, bounds=(0, None), method="highs")
        self.nlp += 1
        return res.fun if res.status == 0 else np.inf

def bnb(orc, h0=1/8, max_lp=60000, tol_feas=1e-9, tol_cert=1e-7, f=None, sense=None):
    """Return ('member', beta) | ('nonmember', min_lower_bound) | ('unknown', info)."""
    cells = []
    n = int(round(1 / h0))
    for i in range(n):
        for j in range(n):
            for k in range(n):
                lo = np.array([i, j, k]) * h0
                if lo.sum() <= 1 + 1e-12:
                    cells.append((lo, h0))
    best_lb_pruned = np.inf
    gmin = np.inf
    while cells:
        nxt = []
        for lo, h in cells:
            c = lo + h / 2
            d = max(0.0, (c.sum() - 1) / 3)
            e = c - d
            beta = np.r_[e, 1 - e.sum()]
            val = orc.g(beta)
            gmin = min(gmin, val)
            if val <= tol_feas:
                return ("member", beta, orc.nlp)
            lb = val - 6 * h
            if lb > tol_cert:
                best_lb_pruned = min(best_lb_pruned, lb)
                continue
            for di in (0, 1):
                for dj in (0, 1):
                    for dk in (0, 1):
                        lo2 = lo + np.array([di, dj, dk]) * h / 2
                        if lo2.sum() <= 1 + 1e-12:
                            nxt.append((lo2, h / 2))
            if orc.nlp > max_lp:
                return ("unknown", dict(gmin=gmin, open_cells=len(nxt) + len(cells), h=h), orc.nlp)
        cells = nxt
    return ("nonmember", best_lb_pruned, orc.nlp)

if __name__ == "__main__":
    D = load(sys.argv[1])
    names = sys.argv[2:] if len(sys.argv) > 2 else list(D)
    for nm in names:
        t0 = time.time()
        orc = Oracle(D[nm])
        st, info, nlp = bnb(orc)
        if st == "member":
            info = "beta=" + np.array2string(np.round(info, 4))
        print(f"{nm:12s} {st:10s} LPs={nlp:6d} t={time.time()-t0:6.1f}s  {info}", flush=True)
