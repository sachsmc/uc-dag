from mccormick import load, decide
D = load("reference/slice.csv"); bad = []
cnt = {}
for nm, p in D.items():
    cls = nm.split("_c")[1]
    if cls == "0": continue
    st, nodes, _ = decide(p, max_nodes=8000)
    cnt[(cls, st)] = cnt.get((cls, st), 0) + 1
    if (cls == "2" and st != "member") or (cls == "1" and st != "nonmember"): bad.append((nm, st, nodes))
print(cnt); print("disagreements:", bad)
