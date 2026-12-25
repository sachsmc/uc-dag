"""Three-way comparison for card C4: R, `fastci2.py` and the direct NLP.

Reads `reference/cases_raw.csv` (written by `region_cases.py`) and
`reference/r_bounds.csv` (written by `region_bounds.R`), runs the Python solver
and the multistart NLP on every case and side, and writes `reference/compare.csv`
and `reference/compare.out`.

Both `fastci2.py` and the NLP give inner bounds (attained effects) and outer
bounds.  The outer bound of R and of Python must not be below an attained effect
of the NLP; that is the check.  Run from `review/independent/`:

    python3 region_compare.py [workers]
"""

import csv
import os
import sys
import numpy as np
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "confidence-bounds", "assessment"))
sys.path.insert(0, HERE)
import region_nlp as nlp  # noqa: E402

CELLS = ["p000", "p100", "p010", "p110", "p001", "p101", "p011", "p111"]
PY_NODES = 2000
PY_GAP = 1e-3
PY_TOL = 1e-3
NLP_SEED = 20261225
COLUMNS = ["name", "source", "method", "crit", "side", "r_outer", "r_inner", "r_complete", "r_status",
           "r_nodes", "r_sec", "py_outer", "py_inner", "py_complete", "py_status", "py_kl", "py_nodes",
           "py_sec", "py_effect_witness", "nlp_effect", "nlp_kl", "nlp_starts", "nlp_feasible",
           "nlp_converged", "nlp_polished", "nlp_complete", "nlp_minus_r_outer", "nlp_minus_py_outer",
           "nlp_minus_r_inner", "nlp_minus_py_inner", "py_inner_minus_r_outer",
           "r_inner_minus_py_outer", "violation_r", "violation_py"] + ["nlp_" + c for c in CELLS]


def canonical(p):
    """fastci2 keeps p in [x, y, z] order; the package order is x + 2 y + 4 z."""
    return np.asarray(p, float).reshape(2, 2, 2).transpose(2, 1, 0).reshape(-1)


def python_bounds(x, crit, side):
    from fastci2 import CI
    a = CI(np.asarray(x, float), crit)
    r = a.bound(side, gap=PY_GAP, tol=PY_TOL, max_nodes=PY_NODES)
    out = dict(py_outer=r["outer"], py_inner=r["inner"], py_complete=bool(r["complete"]),
               py_nodes=r["nodes"], py_sec=round(r["sec"], 3), py_kl=None, py_effect_witness=None)
    wit = r.get("witness")
    if wit is not None:
        p = canonical(wit[2])
        out["py_kl"] = nlp.kl(np.asarray(x, float), np.maximum(p, 0))
        # fastci2 orders the Y types (0,0), (0,1), (1,0), (1,1): never, helped, hurt, always.
        out["py_effect_witness"] = float(np.sum(wit[1] * np.array([0.0, 1.0, -1.0, 0.0])))
    if r["outer"] is None:
        out["py_status"] = "no_compatible_law"
    elif not r["complete"]:
        out["py_status"] = "unfinished"
    else:
        out["py_status"] = "compatible"
    return out


def one(job):
    name, source, method, crit, x, side = job
    x = np.asarray(x, float)
    row = dict(name=name, source=source, method=method, crit=crit, side=side)
    try:
        row.update(python_bounds(x, crit, side))
    except Exception as e:  # noqa: BLE001 - a solver failure is a result
        row.update(py_outer=None, py_inner=None, py_complete=False, py_status="failed: %s" % e,
                   py_nodes=None, py_sec=None, py_kl=None)
    try:
        seed = NLP_SEED + sum(ord(ch) for ch in name) + (0 if side > 0 else 7919)
        best, starts, feas, conv, polished = None, 0, 0, 0, 0
        for sd in (seed, seed + 104729, seed + 209458):
            r = nlp.max_effect(x, crit, side=side, seed=sd)
            starts += r["starts"]
            feas += r["feasible"]
            conv += r["converged"]
            polished += r.get("polished") or 0
            if r["effect"] is not None and (best is None or side * r["effect"] > side * best["effect"]):
                best = r
        if best is None:
            row.update(nlp_effect=None, nlp_kl=None, nlp_starts=starts, nlp_feasible=0, nlp_converged=conv,
                       nlp_polished=None, nlp_complete=False)
        else:
            row.update(nlp_effect=best["effect"], nlp_kl=best["kl"], nlp_starts=starts,
                       nlp_feasible=feas, nlp_converged=conv, nlp_polished=polished,
                       nlp_complete=True)
            for k, v in zip(CELLS, best["p"]):
                row["nlp_" + k] = float(v)
    except Exception as e:  # noqa: BLE001
        row.update(nlp_effect=None, nlp_kl=None, nlp_starts=0, nlp_feasible=0, nlp_converged=0,
                   nlp_polished=None, nlp_complete=False, nlp_error=str(e))
    return row


def num(v):
    try:
        return float(v)
    except (TypeError, ValueError):
        return np.nan


def quantiles(v):
    v = np.asarray([z for z in v if np.isfinite(z)], float)
    if len(v) == 0:
        return "none"
    return "  ".join("%g%% %+.3g" % (100 * p, np.quantile(v, p)) for p in (0, .01, .05, .25, .5, .75, .95, .99, 1))


def main():
    workers = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    with open(os.path.join(HERE, "reference", "cases_raw.csv")) as f:
        cases = list(csv.DictReader(f))
    with open(os.path.join(HERE, "reference", "r_bounds.csv")) as f:
        rb = {(r["name"], r["method"], 1 if r["side"] == "upper" else -1): r for r in csv.DictReader(f)}
    jobs = []
    for c in cases:
        key = (c["name"], c["method"])
        crit = num([r for (nm, me, _), r in rb.items() if (nm, me) == key][0]["crit"])
        for side in (1, -1):
            jobs.append((c["name"], c["source"], c["method"], crit, [int(c[k]) for k in CELLS], side))
    with Pool(workers) as pool:
        rows = pool.map(one, jobs, chunksize=1)
    for r in rows:
        q = rb[(r["name"], r["method"], r["side"])]
        r.update(r_outer=num(q["outer"]), r_inner=num(q["inner"]),
                 r_complete=q["complete"] == "TRUE", r_status=q["status"],
                 r_nodes=int(q["nodes"]), r_sec=num(q["sec"]))
        s = float(r["side"])

        def diff(a, b):
            return np.nan if a is None or b is None else a - b

        for a, b, nm in (("nlp_effect", "r_outer", "nlp_minus_r_outer"),
                         ("nlp_effect", "py_outer", "nlp_minus_py_outer"),
                         ("nlp_effect", "r_inner", "nlp_minus_r_inner"),
                         ("nlp_effect", "py_inner", "nlp_minus_py_inner"),
                         ("py_inner", "r_outer", "py_inner_minus_r_outer"),
                         ("r_inner", "py_outer", "r_inner_minus_py_outer")):
            r[nm] = s * diff(r[a], r[b])
        ok = r["nlp_kl"] is not None and np.isfinite(r["nlp_kl"]) and r["nlp_kl"] <= r["crit"] + 1e-7
        r["violation_r"] = bool(ok and np.isfinite(r["nlp_minus_r_outer"]) and r["nlp_minus_r_outer"] > 1e-6)
        r["violation_py"] = bool(ok and np.isfinite(r["nlp_minus_py_outer"]) and r["nlp_minus_py_outer"] > 1e-6)
    with open(os.path.join(HERE, "reference", "compare.csv"), "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=COLUMNS, extrasaction="ignore")
        w.writeheader()
        for r in rows:
            # Full precision for the law, so that the KL can be recomputed from the file.
            w.writerow({k: (("%.17g" if k.startswith("nlp_p") else "%.10g") % r[k]
                            if isinstance(r.get(k), float) else r.get(k, "")) for k in COLUMNS})

    def col(k):
        return [num(r.get(k)) for r in rows]

    out = []
    w = out.append
    w("Three-way comparison: R (ucbinary), fastci2.py and the direct NLP")
    w("Rows: %d case-method-side combinations from %d cases" % (len(rows), len(cases)))
    crits = sorted({(r["method"], r["crit"]) for r in rows})
    w("Cut-offs: " + ", ".join("%s %.6g" % c for c in crits))
    w("")
    w("Signed differences (positive = NLP is more extreme than the other bound):")
    for label, k in (("NLP - R outer", "nlp_minus_r_outer"), ("NLP - Python outer", "nlp_minus_py_outer"),
                     ("NLP - R inner", "nlp_minus_r_inner"), ("NLP - Python inner", "nlp_minus_py_inner"),
                     ("Python inner - R outer", "py_inner_minus_r_outer"),
                     ("R inner - Python outer", "r_inner_minus_py_outer")):
        w("  %-24s %s" % (label, quantiles(col(k))))
    w("")
    w("Largest |NLP - R outer| %.3g   largest |NLP - Python outer| %.3g" %
      (np.nanmax(np.abs(col("nlp_minus_r_outer"))), np.nanmax(np.abs(col("nlp_minus_py_outer")))))
    w("Violations (NLP outside an outer bound by > 1e-6, with a feasible law): R %d, Python %d" %
      (sum(bool(r["violation_r"]) for r in rows), sum(bool(r["violation_py"]) for r in rows)))
    w("Unfinished: R %d, Python %d.  NLP found no feasible law: %d." %
      (sum(not r["r_complete"] for r in rows), sum(not r["py_complete"] for r in rows),
       sum(not r["nlp_complete"] for r in rows)))
    w("NLP starts per side: min %d, max %d; feasible laws found: min %d, max %d" %
      (min(int(r["nlp_starts"]) for r in rows), max(int(r["nlp_starts"]) for r in rows),
       min(int(r["nlp_feasible"]) for r in rows), max(int(r["nlp_feasible"]) for r in rows)))
    w("")
    w("By group (signed differences, positive = NLP more extreme than the other bound):")
    w("  %-14s %5s %12s %12s %12s %12s %12s" %
      ("source", "sides", "max NLP-Rout", "max NLP-Pyout", "med NLP-Rin", "max NLP-Rin", "min NLP-Rin"))
    for src in ("C2 reference", "rand1000", "new40"):
        sub = [r for r in rows if r["source"] == src]
        if not sub:
            continue
        a = np.array([num(r["nlp_minus_r_outer"]) for r in sub], float)
        b = np.array([num(r["nlp_minus_py_outer"]) for r in sub], float)
        c = np.array([num(r["nlp_minus_r_inner"]) for r in sub], float)
        w("  %-14s %5d %12.3g %12.3g %12.3g %12.3g %12.3g" %
          (src, len(sub), np.nanmax(a), np.nanmax(b), np.nanmedian(c), np.nanmax(c), np.nanmin(c)))
    w("")
    w("Rows with a difference above 0.01 in absolute value:")
    big = [r for r in rows if np.nanmax(np.abs([r["nlp_minus_r_outer"], r["nlp_minus_py_outer"],
                                                r["nlp_minus_r_inner"], r["nlp_minus_py_inner"]])) > 0.01]
    if not big:
        w("  none")
    for r in big:
        w("  %-8s %-9s %-3s R outer %9.5f inner %9.5f%s  py outer %9.5f inner %9.5f%s  nlp %9.5f kl %.1e"
          "  nlp-Router %+.4f  nlp-Pyouter %+.4f  nlp-Rinner %+.4f  nlp-Pyinner %+.4f"
          % (r["name"], r["method"], "max" if r["side"] > 0 else "min", r["r_outer"], r["r_inner"],
             "" if r["r_complete"] else " UNFIN", r["py_outer"], r["py_inner"],
             "" if r["py_complete"] else " UNFIN", r["nlp_effect"], r["nlp_kl"],
             r["nlp_minus_r_outer"], r["nlp_minus_py_outer"], r["nlp_minus_r_inner"], r["nlp_minus_py_inner"]))
    text = "\n".join(out) + "\n"
    # Sanity check on the model: the effect of the generating law should be inside the NLP interval.
    try:
        with open(os.path.join(HERE, "reference", "new40_laws.csv")) as f:
            truth = {r["name"]: float(r["effect"]) for r in csv.DictReader(f)}
    except FileNotFoundError:
        truth = {}
    if truth:
        lo = {r["name"]: r["nlp_effect"] for r in rows if r["side"] < 0 and r["name"] in truth}
        hi = {r["name"]: r["nlp_effect"] for r in rows if r["side"] > 0 and r["name"] in truth}
        inside = sum(1 for k in truth if lo.get(k) is not None and hi.get(k) is not None
                     and lo[k] <= truth[k] <= hi[k])
        text += "\nNew laws at n = 200: the generating effect is inside [NLP min, NLP max] in %d of %d cases.\n" % (
            inside, len(truth))
    with open(os.path.join(HERE, "reference", "compare.out"), "w") as f:
        f.write(text)
    print(text)


if __name__ == "__main__":
    main()
