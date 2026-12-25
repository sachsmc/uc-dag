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
def gapcrit(a):                  # smallest cut-off at which an effect in [lo, hi] is allowed, per observation
    p, lo, hi = a; n = 1000; f = 0.; g = 60.
    for _ in range(12):
        c = (f + g) / 2; r = UC(order(p) * n, c, erange=(lo, hi)).bound(1, gap=1e-3, max_nodes=4000, tol=.02, stop_at_first=True)
        if r["outer"] is None: f = c
        elif r["inner"] is not None: g = c
        else: return None
    return f / n, g / n
def rejp(a):                     # does the region at cut-off c exclude the whole model?
    x, c = a; r = CI(x, c).bound(1, gap=5, max_nodes=300); return r["outer"] is None
if __name__ == "__main__":
    rng = np.random.default_rng(5); P = Pool(14); T0 = time.time()
    print("1. Coverage. p in the region implies coverage, so only samples with LR(p) > cut-off need solving.")
    laws = dict(L)
    for k in range(6): laws[f"random{k+1}"] = law(np.random.default_rng([9, k]), [.2, .5, 1][k % 3], ["weak", "strong"][k // 3])[0]
    ids = dict(zip(laws, P.map(ident, list(laws.values()), 1))); ids["uc_not_iv"] = (0., 0.); ids["p4545"] = (-.8, 0.)
    M = 20000
    print(f"   {M} samples per row. miss_p: true p outside the region. miss_set: some end of the identified set outside the interval.")
    for n in (50, 200, 2000):
        rare = np.r_[1 - 7 * 2.87 / n, np.full(7, 2.87 / n)]; use = dict(laws); e = ident(rare)
        if e[0] is not None: use["rare cells"] = rare; ids["rare cells"] = e
        for l, p in use.items():
            x = rng.multinomial(n, np.asarray(p) / np.sum(p), M); s = LR(x, p, n); out = [np.mean(s > C), np.mean(s > CU)]
            bad = np.where(s > C)[0][:280]; r = np.array(P.map(cover, [(x[i], C, *ids[l]) for i in bad], 4)).reshape(-1, 3)
            f = out[0] / max(len(r), 1); print(f"   n={n:5d} {l:10s} set [{ids[l][0]:.3f}, {ids[l][1]:.3f}]  miss_p: chi2 {out[0]:.4f}, 15.4 {out[1]:.4f}   miss_set chi2: {r[:,0].sum()} of {len(r)} solved (rate {r[:,0].sum()*f:.5f}; {r[:,1].sum()} rejected the model, {r[:,2].sum()} unresolved)", flush=True)
    print(f"   [{time.time()-T0:.0f} s]")
    print("3. Cut-offs and margin of a linear end point, in standard errors (one Wald interval: 1.96)")
    for nm, ks in (("8 cells (this model)", [8]), ("IV, binary, given Z", [4, 4]), ("IV, Song example 3x3x2", [6] * 3), ("3-level Z (12 cells)", [12]), ("3-level Y and Z (18)", [18]), ("8 cells, 5 strata", [8] * 5), ("8 cells, 20 strata", [8] * 20)):
        df = sum(k - 1 for k in ks); g = gr_crit(ks, [2000] * len(ks)); print(f"   {nm:26s} df {df:3d}  chi2 {chi2.ppf(.95, df):6.1f} -> {chi2.ppf(.95, df)**.5:5.2f}   finite-sample {g:6.1f} -> {g**.5:5.2f}")
    print("4. Clustered data analysed as independent (design effect D): P(p outside region), P(a given linear end point missed)")
    for D in (1.5, 2, 3, 5): print(f"   D={D}: {chi2.sf(C / D, 7):.3f}, {norm.sf((C / D)**.5):.4f}")
