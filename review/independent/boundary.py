import numpy as np, sys, csv
from mccormick import load, decide
D = load("reference/dists.csv")
gaps = ["anti_40_50", "p_diag"] + [k for k in D if k.startswith("g") and k not in ("g335", "g483")]
u = np.full(8, 1 / 8)
rows = []
for nm in gaps:
    g = D[nm]
    lo, hi = 0.0, 1.0            # lo: non-member, hi: member
    st, _, _ = decide(u, max_nodes=5000); assert st == "member"
    for _ in range(14):
        mid = 0.5 * (lo + hi)
        st, nodes, info = decide((1 - mid) * g + mid * u, max_nodes=6000)
        if st == "member": hi = mid
        elif st == "nonmember": lo = mid
        else: break
    pm = (1 - hi) * g + hi * u
    st, _, info = decide(pm, max_nodes=6000)
    rows.append([nm, hi, st] + list(pm))
    print(nm, f"boundary lambda in ({lo:.6f}, {hi:.6f}]", st, flush=True)
with open("reference/boundary_members.csv", "w", newline="") as f:
    w = csv.writer(f); w.writerow(["name", "lam", "status"] + [f"c{i}" for i in range(8)]); w.writerows(rows)
