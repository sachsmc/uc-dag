import numpy as np, csv
from mccormick import decide
rows = []
with open("reference/boundary_members.csv") as f:
    r = csv.reader(f); next(r)
    for row in r:
        if row[2] != "member": continue
        p = np.array([float(v) for v in row[3:]])
        st, nodes, info = decide(p, max_nodes=8000)
        assert st == "member"
        rows.append([row[0]] + [repr(float(v)) for v in info["alpha_raw"]] + [repr(float(v)) for v in info["beta_raw"]])
with open("reference/boundary_w.csv", "w", newline="") as f:
    w = csv.writer(f); w.writerow(["name"] + [f"a{i}" for i in range(4)] + [f"b{i}" for i in range(4)]); w.writerows(rows)
