import time, numpy as np
from fastci import *
from scipy.stats import chi2
from scipy.special import gammaln as gl
from scipy.optimize import brentq
def logG(k, n, lam):
    m = np.arange(n + 1); t = gl(n + 1) - m * np.log(n) - gl(n - m + 1) + gl(m + k - 1) - gl(k - 1) - gl(m + 1) + m * np.log(lam); a = t.max(); return a + np.log(np.exp(t - a).sum())
def gr_crit(ks, ns, al=.05):
    ls = np.linspace(1e-6, 1, 4001); g = np.array([sum(logG(k, n, l) for k, n in zip(ks, ns)) for l in ls]); return brentq(lambda c: (g - ls * c / 2).min() - np.log(al), 1, 500)
if __name__ == "__main__":
    # Song et al., Table 1: Z in (Arr, Adv, Sep), X likewise, Y = (no re-offence, re-offence)
    D = np.array([[[81, 10], [0, 0], [1, 0]], [[15, 3], [69, 15], [3, 3]], [[21, 5], [4, 1], [62, 20]]])
    cr = gr_crit([6] * 3, D.sum((1, 2))); print("A. Replication of Song et al., Table 3. GR cut-off (2 LRT scale):", round(cr, 3), " chi-square, 15 df:", round(chi2.ppf(.95, 15), 2))
    con = [(1, 0), (2, 0), (2, 1)]; f = lambda r: "  ".join(f"({a:.3f}, {b:.3f})" for a, b in r)
    print("   plug-in      ", f(iv_ci(D, 0, con, fixed=True)), "\n     published   (0.019, 0.252)  (0.057, 0.343)  (-0.184, 0.312)")
    t = time.time(); r = iv_ci(D, cr, con); t = time.time() - t
    print("   95% CI       ", f(r), f"  [{t:.2f} s for all three]", "\n     published   (-0.374, 0.633)  (-0.346, 0.702)  (-0.583, 0.683)")
    print("   chi-square   ", f(iv_ci(D, chi2.ppf(.95, 15), con)))
    for nm, keep, pub in (("Delete Z=Arr", [1, 2], "(-0.885, 0.621)  (-0.858, 0.691)  (-0.533, 0.639)"), ("Delete Z=Adv", [0, 2], "(-0.407, 0.981)  (-0.285, 0.660)  (-0.953, 0.721)"), ("Delete Z=Sep", [0, 1], "(-0.314, 0.586)  (-0.394, 0.985)  (-0.628, 0.973)")):
        d = D[keep]; print(f"   {nm} ", f(iv_ci(d, gr_crit([6] * 2, d.sum((1, 2))), con)), "\n     published  ", pub)
    print("\nB. UC intervals against the R prototype (chi-square cut-off, counts = n p)")
    C = chi2.ppf(.95, 7); L = dict(pStar=(.36, .01, .09, .04, .04, .09, .01, .36), two_int=(.01, .01, .44, .04, .04, .44, .01, .01), uc_not_iv=(.25, .25, .25, 0, 0, 0, 0, .25), vitA=tuple(np.array([74, 0, 11514, 0, 34, 12, 2385, 9663]) / 23682))
    R = {("pStar", 200): (-.3185, .8910), ("pStar", 1000): (-.2501, .8445), ("pStar", 10000): (-.2153, .8147), ("two_int", 200): (-.9477, .0927), ("two_int", 1000): (-.8985, .0472), ("two_int", 10000): (-.8611, .0295), ("vitA", 23682): (-.5967, .4246), ("uc_not_iv", 200): (-.4159, .4159), ("uc_not_iv", 1000): (-.2797, .2797)}
    for (l, n), v in R.items():
        t = time.time(); lo, hi = uc_ci(np.array(L[l]) * n, C); t = time.time() - t
        print(f"   {l:10s} n={n:6d}  [{lo['outer']:.4f}, {hi['outer']:.4f}]  attained [{lo['inner']:.4f}, {hi['inner']:.4f}]  R [{v[0]:.4f}, {v[1]:.4f}]  nodes {lo['nodes']+hi['nodes']:4d}  LPs {lo['lps']+hi['lps']:5d}  {t:.2f} s  complete {lo['complete'] and hi['complete']}")
    print("\nC. Identified sets at known p")
    for l, p in L.items():
        t = time.time(); lo, hi = uc_id(p); t = time.time() - t; print(f"   {l:10s} [{lo['outer']:.4f}, {hi['outer']:.4f}]  nodes {lo['nodes']+hi['nodes']}  {t:.2f} s")
