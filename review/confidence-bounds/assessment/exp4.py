# Coverage of the confidence set, sample size to see a gap, clustering, growth with the number of cells.
import sys, time, numpy as np
from multiprocessing import Pool
from fastci import *
from fastci2 import CI
from check import gr_crit
from exp1 import L, law, C, CU
from scipy.stats import chi2, norm
def LR(x, p, n):
    with np.errstate(divide="ignore", invalid="ignore"): return 2 * np.where(x > 0, x * np.log(x / (n * np.asarray(p))), 0).sum(-1)
def cover(a):                    # returns (missed, model rejected, unresolved): is each end of the identified set in the set?
    x, c, lo0, hi0 = a; m = CI(x, c); miss = un = 0
    for side, e in ((-1, lo0), (1, hi0)):
        r = m.bound(side, target=e - side * 1e-6, gap=0, tol=.005, max_nodes=1500)
        if r["outer"] is None: return (1, 1, 0)
        if r["inner"] is not None and side * r["inner"] >= side * e - 1e-6: continue
        if side * r["outer"] < side * e - 1e-6: miss = 1
        else: un = 1
    return (miss, 0, un)
def ident(p):
    m = CI(p, 0, fixed=p); r = [m.bound(s, gap=1e-4, max_nodes=3000) for s in (-1, 1)]
    return (None, None) if r[0]["inner"] is None or r[1]["inner"] is None else (r[0]["inner"], r[1]["inner"])
def allowed(a):                  # is some law of the model, with effect in rng, in the region?  True / False / None (unresolved)
    x, c, rng = a; r = CI(x, c, erange=rng).bound(1, gap=1e-4, max_nodes=6000, first=True)
    return False if r["outer"] is None else True if r["inner"] is not None else None
if __name__ == "__main__":
    P = Pool(14); R = (-.6, -.4)
    print("Gap of the two-interval law: is an effect in [-0.6, -0.4] still allowed? LR cut-off per observation")
    ks = np.arange(.0020, .0091, .00025); v = P.map(allowed, [(np.array(L["two_int"]) * 1000, 1000 * k, R) for k in ks], 1); print("  ", dict(zip([round(float(k), 5) for k in ks], v)))
    ok = [k for k, z in zip(ks, v) if z is False]; no = [k for k, z in zip(ks, v) if z is True]
    if ok and no: print("   n needed (counts = n p):", {nm: (int(c / min(no)), int(np.ceil(c / max(ok)))) for nm, c in (("chi2 14.07", C), ("15.4", CU), ("GR 31.2", 31.2))})
    print("Share of samples in which the gap is found:", {n: (lambda v: (float(np.mean([z is False for z in v])), sum(z is None for z in v)))(P.map(allowed, [(x, C, R) for x in np.random.default_rng(3).multinomial(n, L["two_int"], 140)], 2)) for n in (1000, 2000, 3000, 4000, 5000, 7000)}, "(share, unresolved)")
    print("Model check: share of 280 samples rejecting UC at 14.07 (share, unresolved)")
    for l, p in (("X constant, Y=Z", (.5, 0, 0, 0, 0, 0, .5, 0)), ("(0,0,.40,.05,.05,.50,0,0)", (0, 0, .4, .05, .05, .5, 0, 0)), ("(0,0,.50,.10,.20,.20,0,0)", (0, 0, .5, .1, .2, .2, 0, 0)), ("midpoint of two UC laws", (0, 0, .40625, .21875, .15625, .21875, 0, 0)), ("pStar (in UC)", L["pStar"]), ("p4545 (in UC)", L["p4545"])):
        o = {}
        for n in (30, 100, 1000, 10000):
            v = P.map(allowed, [(x, C, None) for x in np.random.default_rng(4).multinomial(n, p, 280)], 2); o[n] = (round(float(np.mean([z is False for z in v])), 3), sum(z is None for z in v))
        print("  ", l, o, flush=True)
