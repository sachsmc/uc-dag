# More levels: counts[x, y, z] with ny, nz levels; effect P(Y(1) = top) - P(Y(0) = top).
import numpy as np, time, itertools, sys
from multiprocessing import Pool
from fastci import UC
from fastci2 import CI
from scipy.stats import chi2
class CIg(CI):
    def __init__(self, c, crit):
        ny, nz = c.shape[1:]; top = ny - 1; e = lambda r: float(r[1] == top) - float(r[0] == top)
        self.my = UC(c, crit, nz=nz, ny=ny, effect=e); self.mz = UC(c.transpose(0, 2, 1), crit, nz=ny, ny=nz, effect=e, on="z")
def job(a):
    ny, nz, n, k = a; rng = np.random.default_rng([ny, nz, n, k]); tz = list(itertools.product(range(nz), repeat=2)); ty = list(itertools.product(range(ny), repeat=2))
    a, b = rng.dirichlet([.5] * len(tz)), rng.dirichlet([.5] * len(ty)); p = np.zeros((2, ny, nz))
    for i, r in enumerate(tz):
        for j, s in enumerate(ty): q = rng.uniform(); p[0, s[0], r[0]] += a[i] * b[j] * q; p[1, s[1], r[1]] += a[i] * b[j] * (1 - q)
    x = rng.multinomial(n, p.reshape(-1) / p.sum()).reshape(2, ny, nz); d = sum(b[j] * (float(s[1] == ny - 1) - float(s[0] == ny - 1)) for j, s in enumerate(ty))
    t = time.time(); m = CIg(x, chi2.ppf(.95, 2 * ny * nz - 1)); lo, hi = m.bound(-1, gap=5e-3, max_nodes=300), m.bound(1, gap=5e-3, max_nodes=300)
    return time.time() - t, lo["complete"] and hi["complete"], hi["outer"] - lo["outer"], lo["outer"] <= d <= hi["outer"], max(lo["inner"] - lo["outer"], hi["outer"] - hi["inner"]) if None not in (lo["inner"], hi["inner"]) else np.nan
if __name__ == "__main__":
    with Pool(14) as P:
        for ny, nz in ((2, 2), (2, 3), (2, 4), (3, 2), (3, 3)):
            r = np.array(P.map(job, [(ny, nz, 1000, k) for k in range(28)], 1), float); print(f"Y {ny} levels, Z {nz} levels: median {np.median(r[:,0]):.1f} s, max {r[:,0].max():.1f}; finished {int(r[:,1].sum())}/28 (max 300 nodes per side); truth inside {int(r[:,3].sum())}/28; mean width {r[:,2].mean():.2f}; worst remaining gap {np.nanmax(r[:,4]):.3f}", flush=True)
