import numpy as np, csv
from mccormick import load, decide
D = load("reference/slice43.csv"); rows = []
for nm, p in D.items():
    if not nm.endswith("_c1"): continue
    st, nodes, info = decide(p, max_nodes=8000)
    if st == "member":
        rows.append([nm] + [repr(float(v)) for v in info["alpha_raw"]] + [repr(float(v)) for v in info["beta_raw"]])
with open("reference/slice43_w.csv", "w", newline="") as f:
    w = csv.writer(f); w.writerow(["name"] + [f"a{i}" for i in range(4)] + [f"b{i}" for i in range(4)]); w.writerows(rows)
print(len(rows))
