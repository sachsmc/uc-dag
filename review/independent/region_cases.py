"""Inputs for the three-way comparison of card C4.

Writes `reference/cases_raw.csv` (name, source, method, eight counts) and
`reference/new40_laws.csv` (the 40 new laws at n = 200 and the parameters that
generated them).  Run from `review/independent/`.
"""

import numpy as np
import region_nlp as nlp

CELLS = ["p000", "p100", "p010", "p110", "p001", "p101", "p011", "p111"]
HERE = "reference"

# The cases of card C2's reference table (review/confidence-bounds/region-solver/reference.R).
P = dict(pStar=(.36, .01, .09, .04, .04, .09, .01, .36),
         two=(.01, .01, .44, .04, .04, .44, .01, .01),
         uni=(.25, .25, .25, 0, 0, 0, 0, .25))
REF = [("pStar", 200), ("pStar", 1000), ("pStar", 10000), ("two", 200), ("two", 1000),
       ("uni", 200), ("uni", 1000)]
VITA = [74, 0, 11514, 0, 34, 12, 2385, 9663]


def new_laws(n=40, size=200, seed=20261225):
    """Random laws of the model: alpha and beta from Dirichlet, gamma from the unit interval."""
    rng = np.random.default_rng(seed)
    rows, pars = [], []
    for k in range(n):
        a = rng.dirichlet(np.full(4, [0.4, 0.8, 1.5, 3.0][k % 4]))
        b = rng.dirichlet(np.full(4, [0.4, 0.8, 1.5, 3.0][(k // 4) % 4]))
        if k % 5 == 4:                      # some laws with a deterministic X
            g = (rng.uniform(size=(4, 4)) < 0.5).astype(float)
        else:
            g = rng.uniform(size=(4, 4))
        p = nlp.law(a, b, g)
        x = rng.multinomial(size, p)
        name = "new%02d" % (k + 1)
        rows.append([name, "new40", "lr"] + list(x))
        pars.append([name, size] + list(a) + list(b) + list(g.reshape(-1)) + list(p) + [nlp.effect(b)])
    return rows, pars


def main():
    rows = []
    for name, n in REF:
        x = np.round(np.array(P[name]) * n).astype(int)
        for method in ("lr", "lr_chisq"):
            rows.append(["%s_n%d" % (name, n), "C2 reference", method] + list(x))
    rows.append(["vitA", "C2 reference", "lr"] + VITA)
    rows.append(["vitA", "C2 reference", "lr_chisq"] + VITA)
    with open("../confidence-bounds/assessment/rand1000.csv") as f:
        for k, line in enumerate(f, start=1):
            x = [int(v) for v in line.strip().split(",") if v]
            if len(x) == 8:
                rows.append(["rand%03d" % k, "rand1000", "lr"] + x)
    new, pars = new_laws()
    rows += new

    with open(HERE + "/cases_raw.csv", "w") as f:
        f.write("name,source,method," + ",".join(CELLS) + "\n")
        for r in rows:
            f.write(",".join(str(v) for v in r) + "\n")
    with open(HERE + "/new40_laws.csv", "w") as f:
        f.write("name,n," + ",".join("a%d" % (i + 1) for i in range(4)) + ","
                + ",".join("b%d" % (i + 1) for i in range(4)) + ","
                + ",".join("g%d%d" % (i + 1, j + 1) for i in range(4) for j in range(4)) + ","
                + ",".join(CELLS) + ",effect\n")
        for r in pars:
            f.write(r[0] + "," + ",".join("%.10g" % v for v in r[1:]) + "\n")
    print("cases_raw.csv:", len(rows), "rows; new40_laws.csv:", len(pars), "rows")


if __name__ == "__main__":
    main()
