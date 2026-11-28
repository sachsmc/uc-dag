import numpy as np, csv
from mccormick import load, decide
D = load("reference/slice.csv"); rows = []
for nm, p in D.items():
    if not nm.endswith("_c1"): continue
    st, nodes, info = decide(p, max_nodes=8000)
    if st == "member":
        rows.append([nm] + list(info["alpha"]) + list(info["beta"]))
with open("reference/slice_w.csv", "w", newline="") as f:
    w = csv.writer(f); w.writerow(["name"] + [f"a{i}" for i in range(4)] + [f"b{i}" for i in range(4)]); w.writerows(rows)
print(len(rows))
