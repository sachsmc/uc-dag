# Prints the summary of speed2.npy (made by exp3.py)
import numpy as np
R = np.load("speed2.npy")
for g in (5e-3, 1e-3):
    for n in (100, 1000, 10000):
        z = R[(R[:, 1] == n) & (R[:, 2] == g)]; t = z[:, 3]; u = z[z[:, 4] == 0]; ok = z[z[:, 5] == 0]
        print(f"target {g}, n={n:6d}: median {np.median(t):.2f} s, 90% {np.quantile(t,.9):.1f}, 99% {np.quantile(t,.99):.1f}, max {t.max():.1f}; unfinished {len(u)} of 300 (largest remaining gap {0 if not len(u) else np.nanmax(np.maximum(u[:,8]-u[:,6], u[:,7]-u[:,9])):.3f}); truth outside {np.sum((ok[:,12]<ok[:,6]-1e-9)|(ok[:,12]>ok[:,7]+1e-9))}; empty {int(z[:,5].sum())}; mean width {np.mean(ok[:,7]-ok[:,6]):.3f}; mean of (set width - Manski width 1) {np.mean(ok[:,7]-ok[:,6])-1:+.3f}")
