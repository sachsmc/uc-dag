"""Independent check of the proofs written by fuzz.R, standard library only.

python3 check.py <directory>

Shares no code with the package. A leaf is checked from the definitions: the bound is an affine function
of the 32 masses, so it is evaluated at the 32 laws that put all mass on one (x, Z type, Y type).
"""
import sys, glob, os
from fractions import Fraction as F
from decimal import Decimal, getcontext
getcontext().prec = 60

RESP = [lambda x: 0, lambda x: 1 - x, lambda x: x, lambda x: 1]
POINTS = [(x, i, j) for x in (0, 1) for i in range(4) for j in range(4)]
CELL = {(x, i, j): x + 2 * RESP[j](x) + 4 * RESP[i](x) for (x, i, j) in POINTS}


def dec(q):
    return Decimal(q.numerator) / Decimal(q.denominator)


def read(path):
    pr = {"rows": [], "tree": []}
    for line in open(path):
        k, *v = line.split()
        if k in ("method", "model", "branch"):
            pr[k] = v[0]
        elif k == "row":
            pr["rows"].append((int(v[0]) - 1, None if v[1] == "NA" else F(v[1]), F(v[2]), F(v[3])))
        elif k in ("empty", "split", "dual"):
            pr["tree"].append((k, v))
        else:
            pr[k] = [F(z) for z in v]
    return pr


def check(pr):
    x, c, (lo, hi) = pr["counts"], pr["cutoff"][0], pr["range"]
    n = sum(x)
    assert all(v >= 0 and v.denominator == 1 for v in x) and n > 0 and lo <= hi
    box = pr["method"] == "box"
    assert (c == 0) if box else (c >= 0)
    for k, at, a, b in pr["rows"]:                       # residual_k(p) >= a + b p for all p in [0, 1]?
        if box:
            assert (a, b) in ((-n * pr["upper"][k], n), (n * pr["lower"][k], -n))
        elif x[k] == 0:
            assert a <= 0 and b == 2 * n
        else:                                            # convex, so the row touches at p = m, where b is the slope
            m = 2 * x[k] / (2 * n - b)
            assert m > 0 and m == at
            true = 2 * dec(x[k]) * dec(x[k] / (n * m)).ln()
            assert dec(a) < true and true - dec(a) < Decimal("1e-15") * dec(x[k])

    def leaf(L, U, v):
        k = int(v[0])
        v = [F(z) for z in v[1:]]
        ids, z, lower, upper, (alo, ahi) = [int(q) for q in v[:k]], v[k:2*k], v[2*k:2*k+16], v[2*k+16:2*k+32], v[2*k+32:]
        assert len(v) == 2 * k + 34 and min(v) >= 0
        tot = [F(0)] * 8
        for r, w in zip(ids, z):
            tot[pr["rows"][r - 1][0]] += w
        best = None
        for pt in POINTS:
            _, i, j = pt
            if pr["model"] == "iv" and i in (1, 2):
                continue
            val = F(0)
            for r, w in zip(ids, z):
                cell, _, a, b = pr["rows"][r - 1]
                val += w / max(1, tot[cell]) * (a + b * (CELL[pt] == cell))
            s, o = (i, j) if pr["branch"] == "z" else (j, i)
            for t in range(4):                           # mult * (L_t o - M_t) and mult * (M_t - U_t o), both <= 0
                val += lower[t + 4 * o] * (L[t] - (t == s)) + upper[t + 4 * o] * ((t == s) - U[t])
            ate = RESP[j](1) - RESP[j](0)
            val += alo * (lo - ate) + ahi * (ate - hi)
            best = val if best is None else min(best, val)
        return best

    def empty(L, U):
        if any(a > b for a, b in zip(L, U)) or sum(L) > 1 or sum(U) < 1:
            return True
        if pr["branch"] == "z":
            return False
        ext = []                                         # greedy: largest value of g . b over the box and the simplex
        for g in ((0, -1, 1, 0), (0, 1, -1, 0)):
            b, left = list(L), 1 - sum(L)
            for t in sorted(range(4), key=lambda t: -g[t]):
                d = min(left, U[t] - L[t]); b[t] += d; left -= d
            ext.append(sum(p * q for p, q in zip(g, b)))
        return ext[0] < lo or -ext[1] > hi

    U0 = [F(1)] * 4
    if pr["model"] == "iv" and pr["branch"] == "z":
        U0[1] = U0[2] = F(0)
    stack, seen, low = [(1, [F(0)] * 4, U0)], set(), None
    while stack:
        i, L, U = stack.pop()
        assert i not in seen
        seen.add(i)
        kind, v = pr["tree"][i - 1]
        if kind == "split":
            assert pr["model"] != "none"
            t, at = int(v[0]) - 1, F(v[1])
            assert L[t] <= at <= U[t]
            stack += [(int(v[2]), L, U[:t] + [at] + U[t+1:]), (int(v[3]), L[:t] + [at] + L[t+1:], U)]
        elif kind == "empty":
            assert empty(L, U)
        else:
            b = leaf(L, U, v)
            assert b > c
            low = b if low is None else min(low, b)
    assert len(seen) == len(pr["tree"])
    return low


files = sorted(glob.glob(os.path.join(sys.argv[1], "*.txt")))
ok = leaves = 0
for f in files:
    pr = read(f)
    try:
        low = check(pr)
        ok += 1
        leaves += sum(k == "dual" for k, _ in pr["tree"])
        if not os.path.basename(f)[0].isdigit():
            print(os.path.basename(f), "residual >=", float(low), "cut-off", float(pr["cutoff"][0]), "range", *map(float, pr["range"]))
    except (AssertionError, IndexError, ValueError) as e:
        print("REJECTED", f, e)
print(ok, "of", len(files), "proofs accepted,", leaves, "leaves with multipliers")
