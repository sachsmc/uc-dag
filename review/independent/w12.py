import numpy as np
from mccormick import load, base_eq, NV, iB
from ate_bnb import sharp, fixed_alpha_lp
from scipy.optimize import linprog
D = load("reference/dists.csv"); p = D["ate_draw12"]
res = sharp(p, +1)
print("cert upper bracket:", res["lower"], res["upper"])
# recover a full witness: search alpha giving the incumbent again via B&B internals is simpler: re-run with alpha grid refine
Aeq, beq = base_eq(p)
best = None
rng = np.random.default_rng(0)
for _ in range(4000):
    a = rng.dirichlet(np.full(4, 0.5))
    r = fixed_alpha_lp(Aeq, beq, a, +1)
    if r is not None and (best is None or r[0] > best[0]): best = (r[0], a, r[1])
print("random-alpha incumbent ATE:", best[0])
np.savetxt("reference/w12.txt", np.r_[best[1], best[2]])
