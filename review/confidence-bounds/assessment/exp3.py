# Speed of the combined solver on sampled counts from random UC laws, one thread per data set.
import numpy as np, time, sys
from multiprocessing import Pool
from fastci2 import CI
from fastci import manski
from exp1 import law, C
def job(a):
    k, n, gap = a; rng = np.random.default_rng([77, k]); p, d = law(rng, [.2, .5, 1][k % 3], ["weak", "strong"][k // 3 % 2]); x = rng.multinomial(n, p); t = time.time()
    m = CI(x, C); lo, hi = m.bound(-1, gap=gap), m.bound(1, gap=gap); t = time.time() - t; mm = manski(x / n)
    return [k, n, gap, t, lo["complete"] and hi["complete"], lo["outer"] is None, *(np.nan if v is None else v for v in (lo["outer"], hi["outer"], lo["inner"], hi["inner"])), *mm, d]
if __name__ == "__main__":
    with Pool(int(sys.argv[1])) as P: R = np.array(P.map(job, [(k, n, g) for g in (5e-3, 1e-3) for n in (100, 1000, 10000) for k in range(300)], 1), float)
    np.save("speed2.npy", R)
    for g in (5e-3, 1e-3):
        for n in (100, 1000, 10000):
            z = R[(R[:, 1] == n) & (R[:, 2] == g)]; t = z[:, 3]; u = z[z[:, 4] == 0]; ok = z[z[:, 5] == 0]
            print(f"target {g}, n={n:6d}: median {np.median(t):.2f} s, 90% {np.quantile(t,.9):.1f}, 99% {np.quantile(t,.99):.1f}, max {t.max():.1f}; unfinished {len(u)} of 300 (largest remaining gap {0 if not len(u) else np.nanmax(np.maximum(u[:,8]-u[:,6], u[:,7]-u[:,9])):.3f}); truth outside {np.sum((ok[:,12]<ok[:,6]-1e-9)|(ok[:,12]>ok[:,7]+1e-9))}; empty {int(z[:,5].sum())}; mean width {np.mean(ok[:,7]-ok[:,6]):.3f}; mean of (set width - Manski width 1) {np.mean(ok[:,7]-ok[:,6])-1:+.3f}")
