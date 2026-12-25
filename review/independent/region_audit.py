"""Recompute the constraint at every NLP law stored in `reference/compare.csv`.

This is the audit of the acceptance criterion of card C4: the effect of a law must not
lie outside an outer bound by more than 1e-6, and the law must really be in the region.
The law is read back from the file (17 significant digits), not from the run.

    python3 region_audit.py
"""

import csv
import os
import sys
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import region_nlp as nlp  # noqa: E402

CELLS = ["p000", "p100", "p010", "p110", "p001", "p101", "p011", "p111"]


def main():
    with open(os.path.join(HERE, "reference", "cases_raw.csv")) as f:
        cases = {(r["name"], r["method"]): r for r in csv.DictReader(f)}
    with open(os.path.join(HERE, "reference", "compare.csv")) as f:
        rows = list(csv.DictReader(f))
    worst_kl = -np.inf
    worst_out = -np.inf
    worst_sum = 0.0
    bad = 0
    for r in rows:
        c = cases[(r["name"], r["method"])]
        x = np.array([int(c[k]) for k in CELLS], float)
        law = np.array([float(r["nlp_" + k]) for k in CELLS])
        v = nlp.kl(x, law)
        crit = float(r["crit"])
        worst_kl = max(worst_kl, v - crit)
        worst_sum = max(worst_sum, abs(law.sum() - 1.0))
        if not v <= crit + 1e-7:
            bad += 1
            print("law outside the region:", r["name"], r["method"], r["side"], "%.10g" % v, crit)
        if r["nlp_effect"] not in ("", None):
            for other in ("r_outer", "py_outer"):
                if r[other] not in ("", "nan", None):
                    out = float(r["side"]) * (float(r["nlp_effect"]) - float(r[other]))
                    worst_out = max(worst_out, out)
                    if out > 1e-6:
                        print("effect outside an outer bound:", r["name"], r["method"], r["side"],
                              other, "%.6g" % out)
    print("%d laws; largest KL excess over the cut-off %.3g; largest |sum(law) - 1| %.2g"
          % (len(rows), worst_kl, worst_sum))
    print("largest effect outside an outer bound %.3g; laws failing the 1e-7 test: %d"
          % (worst_out, bad))


if __name__ == "__main__":
    main()
