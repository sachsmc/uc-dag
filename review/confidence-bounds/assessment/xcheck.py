import numpy as np, csv
from fastci2 import CI
from exp1 import C, L
R = np.load("speed2.npy"); z = R[(R[:, 1] == 1000) & (R[:, 2] == 5e-3)]; z = {int(a[0]): a for a in z}
d = [(int(r["k"]) - 1, float(r["lo"]), float(r["hi"])) for r in csv.DictReader(open("rand1000-R.csv"))]
# outer (R) must not cut into attained (Python) and vice versa; both within the 0.005 target
e = np.array([(lo - z[k][8], z[k][9] - hi, abs(lo - z[k][6]), abs(hi - z[k][7])) for k, lo, hi in d]); print("56 data sets: max violation of R outer by Python attained effects", e[:, :2].max().round(5), "; max difference of outer ends", e[:, 2:].max(0).round(4))
np.set_printoptions(precision=5, suppress=True, linewidth=150)
p = np.array(L["uc_not_iv"]); print("types: Z", CI(p * 100, C).my.tz)
for n in (1e4, 1e6, 1e8):
    r = CI(p * n, C).bound(1, gap=2e-4, tol=1e-3, max_nodes=8000); a, b, q = r["witness"]; dl = r["inner"]; print(f"n={n:.0e} effect {dl:.4f} radius/effect^2 {np.abs(q-p.reshape(2,2,2).transpose(2,1,0).reshape(-1)).max()/dl**2:.3f}\n  alpha {a}\n  beta  {b}\n  p[x,y,z] {q}")
