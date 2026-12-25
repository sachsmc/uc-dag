# Unrestricted search for the worst p at the candidate uniform cut-off (exact tails, rounding up = conservative).
import numpy as np, sys
from multiprocessing import Pool
from scipy.optimize import minimize
src = open("tail.py").read(); a = src.index("H = 0.01"); b = src.index("K = int("); head = "import numpy as np\nfrom scipy.stats import chi2, poisson\n"
exec(head + src[a:b]); H = 0.02
def job(a):
    n, s, c = a; rng = np.random.default_rng([n, s])
    def f(z): p = np.exp(z - z.max()); return -tail_exact(p / p.sum(), n, [c], True)[0]
    if s == 0: z0 = np.log(np.r_[np.full(7, 2.9 / n), max(1 - 20.3 / n, 2.9 / n)])
    elif s == 1: z0 = np.zeros(8)
    else: z0 = np.log(rng.dirichlet(np.full(8, [.2, .5, 1, 3][s % 4])) + .3 / n)
    r = minimize(f, z0, method="Nelder-Mead", options=dict(maxfev=260, xatol=.01, fatol=1e-6)); p = np.exp(r.x - r.x.max()); return n, -r.fun, np.sort(np.round(n * p / p.sum(), 2))
if __name__ == "__main__":
    with Pool(6) as P: R = P.map(job, [(n, s, c) for n, c in ((20, 15.8), (30, 15.4), (50, 15.4), (100, 15.4), (200, 15.4)) for s in range(10)], 1)
    for n in (20, 30, 50, 100, 200): r = max((x for x in R if x[0] == n), key=lambda x: x[1]); print(f"n={n}: largest P(LR > cut-off) found {r[1]:.4f} at expected counts {[float(v) for v in r[2]]}")
