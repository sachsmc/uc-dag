import numpy as np
src = open("worst.py").read().split("def job")[0]; exec(src); H = 0.004
print("Tail at the worst laws found, statistic rounded down / up (step 0.004)")
for n, x in ((20, [2.5] * 8), (30, [2.92] * 7 + [9.56]), (50, [2.8] * 7 + [30.4]), (100, [2.86] * 7 + [79.98]), (200, [2.91] * 7 + [179.63])):
    cs = [14.067, 15.4, 15.5, 15.6, 15.8]; p = np.array(x) / sum(x); lo, up = tail_exact(p, n, cs), tail_exact(p, n, cs, True); print(f"n={n}:", "  ".join(f"{c}: {a:.4f}-{b:.4f}" for c, a, b in zip(cs, lo, up)), flush=True)
