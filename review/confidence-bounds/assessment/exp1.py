
import sys, time, numpy as np
from multiprocessing import Pool
from fastci import *
from check import gr_crit
from scipy.stats import chi2
C = chi2.ppf(.95, 7); CU = 15.4; TY = [(0, 0), (1, 0), (0, 1), (1, 1)]     # never, hurt, helped, always  as (r(0), r(1))
L = dict(pStar=(.36, .01, .09, .04, .04, .09, .01, .36), two_int=(.01, .01, .44, .04, .04, .44, .01, .01), uc_not_iv=(.25, .25, .25, 0, 0, 0, 0, .25), p4545=(0, 0, .45, .05, .05, .45, 0, 0), vitA=tuple(np.array([74, 0, 11514, 0, 34, 12, 2385, 9663]) / 23682))
def law(rng, shape, kernel):
    a, b = rng.dirichlet([shape] * 4), rng.dirichlet([shape] * 4); q = rng.uniform(size=(4, 4)) if kernel == "weak" else rng.integers(0, 2, (4, 4)).astype(float)
    p = np.zeros((2, 2, 2))
    for i in range(4):
        for j in range(4):
            p[0, TY[j][0], TY[i][0]] += a[i] * b[j] * q[i, j]; p[1, TY[j][1], TY[i][1]] += a[i] * b[j] * (1 - q[i, j])
    return p.transpose(2, 1, 0).reshape(-1), b[2] - b[1]
def both(cnt, crit, on="y", **k):
    m = UC(order(cnt) if on == "y" else order(cnt).transpose(0, 2, 1), crit, on=on); t = time.time(); lo, hi = m.bound(-1, **k), m.bound(1, **k); return lo, hi, time.time() - t
def rate(a):
    l, n = a; lo, hi, t = both(np.array(L[l]) * n, C, gap=2e-4 if n > 1e5 else 5e-4, max_nodes=60000); return l, n, lo["outer"], hi["outer"], lo["complete"] and hi["complete"], t
def speed(a):
    k, n = a; rng = np.random.default_rng([77, k]); p, d = law(rng, [.2, .5, 1][k % 3], ["weak", "strong"][k // 3 % 2]); x = rng.multinomial(n, p)
    r = []
    for on in ("y", "z"):
        lo, hi, t = both(x, C, on, gap=1e-3, max_nodes=5000); r += [t, lo["nodes"] + hi["nodes"], lo["complete"] and hi["complete"], lo["outer"], hi["outer"]]
    mlo, mhi = manski(x / n); return [k, n] + r + [mlo, mhi, d]
if __name__ == "__main__":
    with Pool(14) as P:
        print("1. Excess of the interval over the identified set, chi-square cut-off, counts = n p")
        ids = dict(pStar=(-.2, .8), two_int=(-37 / 44, 1 / 44), uc_not_iv=(0, 0), p4545=(-.8, 0)); R = P.map(rate, [(l, n) for l in ids for n in (100, 1000, 10000, 100000, 1000000)], 1)
        for l in ids:
            e = [(n, ids[l][0] - lo, hi - ids[l][1], c) for (m, n, lo, hi, c, t) in R if m == l]
            print(f"   {l:10s}", "  ".join(f"n=1e{int(np.log10(n))}: {a:.4f}/{b:.4f}{'' if c else '*'}" for n, a, b, c in e), "  slope", np.round(np.polyfit(np.log([x[0] for x in e]), np.log([x[1] + x[2] for x in e]), 1)[0], 2))
