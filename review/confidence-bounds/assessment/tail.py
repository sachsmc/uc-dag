# Is the critical value valid?  LR = 2 n KL(phat || p), k cells.
# A. Guo-Richardson: G does not depend on p, formula, MGF bound (exact enumeration, rational where possible).
# B. Exact tail P(LR > c) for given p and n, bracketed rigorously by rounding the statistic down / up on a grid.
# C. Worst case over p of P(LR > chi2 cut-off), and the cut-off for which the worst case is 5%.
import numpy as np, itertools, sys
from fractions import Fraction as Fr
from math import comb, factorial, lgamma, log, exp
from scipy.stats import chi2, poisson
from scipy.optimize import minimize_scalar, brentq, minimize
rng = np.random.default_rng(1)

def comps(n, k):
    if k == 1: yield (n,); return
    for i in range(n + 1):
        for r in comps(n - i, k - 1): yield (i,) + r
def multinom(x):
    r = factorial(sum(x))
    for i in x: r //= factorial(i)
    return r
def G_formula(k, n, lam): return sum(Fr(factorial(n), n**m * factorial(n - m)) * comb(m + k - 2, k - 2) * lam**m for m in range(n + 1))
print("A. Guo-Richardson, exact rational check of Prop. 1 and Thm 1, and of MGF <= G")
bad = 0; cnt = 0; tight = []
for k, n in [(2, 5), (3, 6), (4, 6), (6, 5), (8, 4)]:
    for rep in range(6):
        w = rng.integers(0 if rep else 1, 9, k); w[0] += 1; p = [Fr(int(a), int(w.sum())) for a in w]
        for lam in (Fr(1, 4), Fr(2, 3), Fr(1)):
            g = Fr(0); phi = 0.0
            for x in comps(n, k):
                t = Fr(1); f = 1.0
                for xi, pi in zip(x, p):
                    t *= (lam * Fr(xi, n) + (1 - lam) * pi)**xi
                    if xi: f *= (xi / n)**(float(lam) * xi) * (float(pi)**((1 - float(lam)) * xi) if lam < 1 else (1.0 if True else 0))
                g += multinom(x) * t; phi += multinom(x) * f
            cnt += 1; bad += (g != G_formula(k, n, lam)) or (phi > float(g) * (1 + 1e-12)); tight.append(phi / float(g))
print(f"   {cnt} cases, {bad} failures; MGF / bound ranges {min(tight):.3f} to {max(tight):.3f}")

def logG(k, n, lam):
    m = np.arange(n + 1); from scipy.special import gammaln as gl
    t = gl(n + 1) - m * np.log(n) - gl(n - m + 1) + gl(m + k - 1) - gl(k - 1) - gl(m + 1) + m * np.log(lam)
    a = t.max(); return a + np.log(np.exp(t - a).sum())
def gr_bound(c, k, n):          # bound on P(LR > c); grid then polish, because the problem can have several minima
    ls = np.linspace(1e-6, 1, 101); v = [-l * c / 2 + logG(k, n, l) for l in ls]; i = int(np.argmin(v))
    r = minimize_scalar(lambda l: -l * c / 2 + logG(k, n, l), bounds=(ls[max(i - 1, 0)], ls[min(i + 1, 100)]), method="bounded", options=dict(xatol=1e-10))
    return min(1, exp(min(r.fun, v[i])))
def gr_crit(k, n, a=.05): return brentq(lambda c: gr_bound(c, k, n) - a, 2 * (k - 1), 400)

H = 0.01                         # grid step of the statistic
def dev(x, mu): x = np.asarray(x, float); return 2 * (np.where(x > 0, x * np.log(np.maximum(x, 1e-300) / mu), 0) - (x - mu))
def tail_exact(p, n, cs, up=False):
    """P(LR > c): LR is a sum of Poisson deviances given that the counts sum to n. Dynamic programme on (count, statistic)."""
    p = np.asarray(p, float); p = p[p > 0]; Gm = int(max(cs) / H) + 60
    S = np.zeros((n + 1, Gm + 1)); S[0, 0] = 1.0        # last column: statistic beyond the grid (all terms are >= 0)
    for pi in p:
        mu = n * pi; lo, hi = int(poisson.ppf(1e-13, mu)), int(min(n, poisson.isf(1e-13, mu)))
        T = np.zeros_like(S)
        for x in range(max(lo, 0), hi + 1):
            w = poisson.pmf(x, mu); d = dev(x, mu) / H; s = int(np.ceil(d) if up else np.floor(d + 1e-9)); s = min(s, Gm)
            A = S[:n + 1 - x]; B = T[x:]
            if s == 0: B += w * A
            else:
                B[:, s:Gm] += w * A[:, :Gm - s]; B[:, Gm] += w * A[:, Gm - s:].sum(1)
        S = T
    r = S[n] / S[n].sum()
    return [r[int(round(c / H)) + 1:].sum() for c in cs]
def tail_limit(lams, rest, cs, up=False):
    """n -> infinity with cells of fixed expected count lams, `rest` further degrees of freedom from large cells."""
    Gm = int(max(cs) / H) + 60; r = np.zeros(Gm + 1); r[0] = 1
    for mu in lams:
        T = np.zeros_like(r)
        for x in range(int(poisson.isf(1e-14, mu)) + 1):
            w = poisson.pmf(x, mu); d = dev(x, mu) / H; s = min(int(np.ceil(d) if up else np.floor(d + 1e-9)), Gm)
            if s == 0: T += w * r
            else: T[s:Gm] += w * r[:Gm - s]; T[Gm] += w * r[Gm - s:].sum()
        r = T
    if rest == 0: return [r[int(round(c / H)) + 1:].sum() for c in cs]
    g = np.arange(Gm) * H; return [(r[:Gm] * chi2.sf(np.maximum(c - g, 0), rest)).sum() + r[Gm] for c in cs]

K = int(sys.argv[1]) if len(sys.argv) > 1 else 8; C0 = chi2.ppf(.95, K - 1)
print(f"\nB. Sanity, k = {K}: exact tail at c = {C0:.2f} against simulation")
for p, n in [((.36, .01, .09, .04, .04, .09, .01, .36), 200), ((.93,) + (.01,) * 7, 100)]:
    if K != 8: break
    lo, up = tail_exact(p, n, [C0])[0], tail_exact(p, n, [C0], True)[0]
    x = rng.multinomial(n, p, 400000); s = sum(dev(x[:, i], n * p[i]) for i in range(8)); print(f"   n={n}: exact in [{lo:.4f}, {up:.4f}], simulated {np.mean(s > C0):.4f}")

print(f"\nC. Large n, some cells rare (expected count lam each): worst P(LR > {C0:.2f}) over lam")
best = (0,)
for r in range(1, K):
    f = lambda l: -tail_limit([l] * r, K - 1 - r, [C0])[0]
    ls = np.geomspace(.05, 12, 70); v = [f(l) for l in ls]; i = int(np.argmin(v)); print(f"   {r} rare cells: worst {-v[i]:.4f} at lam = {ls[i]:.2f}"); best = max(best, (-v[i], r, ls[i]))
def crit_limit(obj_c):            # worst case over unequal rare counts, by local search from several starts
    def neg(z): return -tail_limit(np.exp(z), 0, [obj_c])[0]
    out = (0, None)
    for s in range(8):
        z0 = np.log(best[2]) + (rng.normal(0, .5, K - 1) if s else np.zeros(K - 1)); q = minimize(neg, z0, method="Nelder-Mead", options=dict(maxiter=500, xatol=1e-3, fatol=1e-7))
        out = max(out, (-q.fun, tuple(np.round(np.sort(np.exp(q.x)), 2))), key=lambda t: t[0])
    return out
w = crit_limit(C0); print(f"   unequal rare counts, local search: {w[0]:.4f} at expected counts {w[1]}")
lsf = np.geomspace(.2, 6, 60)
worst_eq = lambda c: max(tail_limit([l] * r, K - 1 - r, [c])[0] for r in range(1, K) for l in lsf[::3])
c5 = brentq(lambda c: worst_eq(c) - .05, C0, C0 + 12, xtol=.02); w5 = crit_limit(c5)
print(f"   cut-off with worst case 5% (equal rare counts): {c5:.2f}; local search at that cut-off finds {w5[0]:.4f}")
print("\n   finite n, exact: worst case over [r rare cells with common expected count lam, the rest equal]")
print("     n    P(LR>chi2 cut-off)  at (r, lam)   cut-off for 5%   GR cut-off  P(LR > GR cut-off)")
for n in (20, 50, 100, 200, 500):
    grid = [(r, l) for r in range(0, K) for l in (np.geomspace(.1, min(8, .95 * n / max(r, 1)), 16) if r else [1.])]
    P = lambda r, l: np.r_[np.full(r, l / n), np.full(K - r, (1 - r * l / n) / (K - r))]
    cg = gr_crit(K, n); cs = np.r_[C0, np.arange(C0, C0 + 8, .1), cg]
    T = np.array([tail_exact(P(r, l), n, cs) for r, l in grid]); m = T.max(0); i = int(T[:, 0].argmax())
    print(f"   {n:4d}   {m[0]:.4f}             ({grid[i][0]}, {grid[i][1]:.2f})     {cs[1:-1][np.argmax(m[1:-1] <= .05)]:.1f}            {cg:.2f}      {m[-1]:.1e}", flush=True)
print("\n   GR cut-off:", ", ".join(f"n={n}: {gr_crit(K, n):.2f}" for n in (1000, 10000, 100000)), f"; limit {brentq(lambda t: (K-1-t)+(K-1)*log(t/(K-1))-log(.05), K-1, 200)*2:.2f}")
