import numpy as np
from exp1 import law
for_k = []
for k in range(56):
    rng = np.random.default_rng([77, k]); p, d = law(rng, [.2, .5, 1][k % 3], ["weak", "strong"][k // 3 % 2]); for_k.append(rng.multinomial(1000, p))
np.savetxt("rand1000.csv", np.array(for_k), fmt="%d", delimiter=",")
