# The n^(-1/4) example: a family of UC laws whose effect moves by about 2e while p moves by e^2.
from fractions import Fraction as F
import numpy as np
from fastci import UC
for e in (F(1, 10), F(1, 100), F(1, 1000)):
    h = F(1, 2); a = h + e; never = h - e; always = F(1, 4) / a; helped = 1 - never - always      # shares; Z: always 0 with a, Z = X with 1 - a
    # who is treated: never & "Z always 0"; helped or always & "Z = X". Everyone else is untreated.
    p = {(1, 0, 0): a * never, (1, 1, 1): (1 - a) * (helped + always), (0, 1, 0): a * always, (0, 0, 0): a * helped + (1 - a) * never}
    assert sum(p.values()) == 1 and min(helped, always, never) >= 0
    dev = {k: v - F(1, 4) for k, v in p.items()}; assert dev[1, 0, 0] == dev[1, 1, 1] == -e**2 and dev[0, 1, 0] == 0 and dev[0, 0, 0] == 2 * e**2
    print(f"e = {e}: effect {float(helped):.6f} (2e = {float(2*e)}), largest change in p {float(2*e**2):.1e}")
