"""Inner bounds for the ATE over a likelihood region, by direct local optimization.

The model is written from the definition of the UC graph in the README, not from
`ucbinary` or from `assessment/fastci2.py`.

Binary X, Y and Z.  A person has a Z type i = (z(0), z(1)) and a Y type
j = (y(0), y(1)), where z(x) is the value Z takes when X = x.  The types have
probabilities P(i) = alpha_i and P(j) = beta_j, and U1 is independent of U2, so
the pair (i, j) has probability alpha_i beta_j.  X is a function of the two types
and possibly of further randomness: gamma[i, j] = P(X = 0 | i, j).  Hence

    p(0, y(j), z(i)) = alpha_i beta_j gamma[i, j]
    p(1, y(j), z(i)) = alpha_i beta_j (1 - gamma[i, j])

with cells ordered p000, p100, p010, p110, p001, p101, p011, p111 (x fastest).
The effect is E[Y(1) - Y(0)] = sum_j beta_j (y_j(1) - y_j(0)) = beta_helped -
beta_hurt, which depends on beta only.

For counts x, n = sum(x) and cut-off c, the region is
{p : 2 n KL(phat || p) <= c} with phat = x / n.  Every (alpha, beta, gamma) whose
law satisfies the constraint is a law of the model in the region, so its effect
is attained and the values below are inner bounds.  The optimization is local
(SciPy SLSQP) and multistart; nothing here is a proof, and a search that finds
no law is reported as such, never as "no compatible law" on its own.
"""

import numpy as np
from scipy.optimize import minimize

# Y types and Z types: (value with X = 0, value with X = 1).
TYPES = np.array([[0.0, 0.0], [1.0, 0.0], [0.0, 1.0], [1.0, 1.0]])  # never, hurt, helped, always
K = 4
HELPED, HURT = 2, 1


def _incidence():
    a0 = np.zeros((8, K * K))
    a1 = np.zeros((8, K * K))
    for i in range(K):
        for j in range(K):
            k = i * K + j
            a0[int(2 * TYPES[j, 0] + 4 * TYPES[i, 0]), k] = 1.0
            a1[int(1 + 2 * TYPES[j, 1] + 4 * TYPES[i, 1]), k] = 1.0
    return a0, a1


A0, A1 = _incidence()


def law(alpha, beta, gamma):
    """The eight cell probabilities of the model given alpha, beta and gamma."""
    w = np.outer(np.asarray(alpha, float), np.asarray(beta, float)).reshape(-1)
    g = np.asarray(gamma, float).reshape(-1)
    return A0 @ (w * g) + A1 @ (w * (1.0 - g))


def effect(beta):
    """E[Y(1) - Y(0)] = beta_helped - beta_hurt."""
    return float(beta[HELPED] - beta[HURT])


def kl(counts, p):
    """2 n KL(phat || p).  Infinite when a cell with a positive count has p <= 0."""
    c = np.asarray(counts, float)
    p = np.asarray(p, float)
    pos = c > 0
    if np.any(p[pos] <= 0):
        return np.inf
    n = c.sum()
    return float(2 * np.sum(c[pos] * np.log(c[pos] / (n * p[pos]))))


def feasible(counts, crit, alpha, beta, gamma, tol=1e-7):
    """Recompute the law and the constraint; returns (law, kl, feasible)."""
    p = law(alpha, beta, gamma)
    v = kl(counts, p)
    return p, v, bool(v <= crit + tol)


def _unpack(x):
    return x[:K], x[K:2 * K], x[2 * K:].reshape(K, K)


def _pack(alpha, beta, gamma):
    return np.concatenate([alpha, beta, np.asarray(gamma, float).reshape(-1)])


def _law_and_jac(x):
    """The law and its derivatives with respect to alpha, beta and gamma."""
    a, b, g = _unpack(x)
    w = np.outer(a, b).reshape(-1)
    gf = g.reshape(-1)
    d = A0 * gf + A1 * (1.0 - gf)
    p = d @ w
    dg = (A0 - A1) * w
    da = (d.reshape(8, K, K) * b[None, None, :]).sum(2)
    db = (d.reshape(8, K, K) * a[None, :, None]).sum(1)
    return p, dg, da, db


def _kl_and_grad(x, counts, ph, pos, clip=1e-12):
    """Smoothed 2 n KL and its gradient with respect to x (p is clipped at `clip`)."""
    p, dg, da, db = _law_and_jac(x)
    q = np.maximum(p, clip)
    v = float(2 * np.sum(counts[pos] * np.log(ph[pos] / q[pos])))
    gp = np.zeros(8)
    gp[pos] = -2 * counts[pos] / q[pos]
    return v, np.concatenate([gp @ da, gp @ db, gp @ dg])


def _slsqp(counts, crit, side, x0, maxiter=300, ftol=1e-12):
    c = np.asarray(counts, float)
    n = c.sum()
    ph = c / n
    pos = c > 0

    def fun(x):
        b = x[K:2 * K]
        grad = np.zeros(2 * K + K * K)
        grad[K + HURT] = side
        grad[K + HELPED] = -side
        return -side * (b[HELPED] - b[HURT]), grad

    jac_a = np.concatenate([np.ones(K), np.zeros(K + K * K)])
    jac_b = np.zeros(2 * K + K * K)
    jac_b[K:2 * K] = 1.0

    def ineq(x):
        v, g = _kl_and_grad(x, c, ph, pos)
        return np.array([crit - v]), -g[None, :]

    cons = [{"type": "eq", "fun": lambda x: np.array([x[:K].sum() - 1.0]), "jac": lambda x: jac_a[None, :]},
            {"type": "eq", "fun": lambda x: np.array([x[K:2 * K].sum() - 1.0]), "jac": lambda x: jac_b[None, :]},
            {"type": "ineq", "fun": lambda x: ineq(x)[0], "jac": lambda x: ineq(x)[1]}]
    bounds = [(0.0, 1.0)] * (2 * K + K * K)
    return minimize(fun, x0, jac=True, method="SLSQP", bounds=bounds, constraints=cons,
                    options={"maxiter": maxiter, "ftol": ftol})


def _mix(v, eps):
    v = np.asarray(v, float)
    return (1.0 - eps) * v + eps / len(v)


def starts(side, rng, n_random=16, n_sparse=6):
    """Random, vertex and objective-aligned starting points."""
    out = []
    for _ in range(n_random):
        out.append(_pack(rng.dirichlet(np.ones(K)), rng.dirichlet(np.ones(K)), rng.uniform(size=(K, K))))
    for _ in range(n_sparse):
        out.append(_pack(rng.dirichlet(np.full(K, 0.25)), rng.dirichlet(np.full(K, 0.25)),
                         rng.uniform(size=(K, K))))
    for i in range(K):
        for j in range(K):
            e = np.zeros(K)
            e[i] = 1.0
            f = np.zeros(K)
            f[j] = 1.0
            out.append(_pack(_mix(e, 0.04), _mix(f, 0.04), np.full((K, K), 0.5)))
    for eps in (0.5, 0.85, 0.97):
        e = np.zeros(K)
        e[HELPED if side > 0 else HURT] = 1.0
        for _ in range(3):
            out.append(_pack(_mix(e, eps), rng.dirichlet(np.ones(K)), rng.uniform(size=(K, K))))
    return out


def max_effect(counts, crit, side=1, seed=0, n_random=16, n_sparse=6, extra_starts=(), maxiter=120,
               polish=False, n_polish=3):
    """Most extreme attained effect found by multistart SLSQP.

    side = +1 for the maximum, -1 for the minimum.  Returns a dict with the effect,
    the constraint value at the returned law (recomputed exactly), the parameters,
    and counts of starts and feasible answers.  `complete` is False when no feasible
    law was found at all: the search is then unfinished, not a proof of infeasibility.
    """
    rng = np.random.default_rng(seed)
    c = np.asarray(counts, float)
    x0s = starts(side, rng, n_random, n_sparse) + [np.asarray(z, float) for z in extra_starts]
    best = None
    n_feasible = 0
    n_ok = 0
    for x0 in x0s:
        a0, b0, g0 = _unpack(x0)
        x0 = _pack(np.maximum(a0, 0) / np.sum(np.maximum(a0, 0)),
                   np.maximum(b0, 0) / np.sum(np.maximum(b0, 0)),
                   np.clip(g0, 0.0, 1.0))
        res = _slsqp(c, crit, side, x0, maxiter=maxiter)
        n_ok += int(res.success)
        a, b, g = _unpack(res.x)
        a = np.maximum(a, 0.0)
        b = np.maximum(b, 0.0)
        a = a / a.sum() if a.sum() > 0 else np.full(K, 1.0 / K)
        b = b / b.sum() if b.sum() > 0 else np.full(K, 1.0 / K)
        p, v, ok = feasible(c, crit, a, b, g)
        if not ok:
            continue
        n_feasible += 1
        e = effect(b)
        if best is None or side * e > side * best["effect"]:
            best = dict(effect=e, kl=v, alpha=a, beta=b, gamma=np.clip(g, 0.0, 1.0), p=p,
                        success=bool(res.success), message=str(res.message))
    if best is None:
        return dict(effect=None, kl=None, alpha=None, beta=None, gamma=None, p=None, complete=False,
                    starts=len(x0s), feasible=0, converged=n_ok, polished=0)
    if polish:
        best = _polish(c, crit, side, best, n_polish)
    best.update(complete=True, starts=len(x0s), feasible=n_feasible, converged=n_ok)
    return best


def min_kl(counts, beta=None, seed=0, n_starts=12, maxiter=300):
    """Smallest 2 n KL found over the model (beta fixed if given).  Multistart SLSQP."""
    rng = np.random.default_rng(seed)
    c = np.asarray(counts, float)
    n = c.sum()
    ph = c / n
    pos = c > 0
    fixed = None if beta is None else np.asarray(beta, float) / np.sum(beta)
    best = None
    for _ in range(n_starts):
        a = rng.dirichlet(np.ones(K))
        b = fixed if fixed is not None else rng.dirichlet(np.ones(K))
        g = rng.uniform(size=(K, K))
        x0 = _pack(a, b, g)

        def fun(x, c=c, ph=ph, pos=pos, fixed=fixed):
            v, grad = _kl_and_grad(x, c, ph, pos)
            if fixed is not None:
                grad = grad.copy()
                grad[K:2 * K] = 0.0
            return v, grad

        cons = []
        if fixed is None:
            jac = np.zeros(2 * K + K * K)
            jac[K:2 * K] = 1.0
            cons.append({"type": "eq", "fun": lambda x: np.array([x[K:2 * K].sum() - 1.0]), "jac": lambda x: jac[None, :]})
        jac_a = np.concatenate([np.ones(K), np.zeros(K + K * K)])
        cons.append({"type": "eq", "fun": lambda x: np.array([x[:K].sum() - 1.0]), "jac": lambda x: jac_a[None, :]})
        bounds = [(0.0, 1.0)] * (2 * K + K * K)
        if fixed is not None:
            for k in range(K):
                bounds[K + k] = (fixed[k], fixed[k])
        res = minimize(fun, x0, jac=True, method="SLSQP", bounds=bounds, constraints=cons,
                       options={"maxiter": maxiter, "ftol": 1e-12})
        a, b, g = _unpack(res.x)
        a = np.maximum(a, 0.0)
        a = a / a.sum() if a.sum() > 0 else np.full(K, 1.0 / K)
        b = np.maximum(b, 0.0)
        b = b / b.sum() if b.sum() > 0 else np.full(K, 1.0 / K)
        p = law(a, b, g)
        v = kl(c, p)
        if best is None or v < best[0]:
            best = (v, a, b, np.clip(g, 0.0, 1.0), p)
    return dict(kl=best[0], alpha=best[1], beta=best[2], gamma=best[3], p=best[4])


def _min_kl_at_beta(counts, beta, warm, seed, n_starts=3, maxiter=200):
    """Smallest KL at a fixed beta, starting from the warm start and a few random ones."""
    rng = np.random.default_rng(seed)
    c = np.asarray(counts, float)
    ph = c / c.sum()
    pos = c > 0
    best = None
    wa, _, wg = _unpack(warm)
    cands = [(np.clip(wa, 1e-9, 1.0), np.clip(wg, 0.0, 1.0))]
    for _ in range(max(0, n_starts - 1)):
        cands.append((rng.dirichlet(np.ones(K)), rng.uniform(size=(K, K))))
    for a0, g0 in cands:
        a0 = a0 / a0.sum()
        x0 = _pack(a0, beta, g0)
        jac_a = np.concatenate([np.ones(K), np.zeros(K + K * K)])

        def fun(x, c=c, ph=ph, pos=pos):
            v, grad = _kl_and_grad(x, c, ph, pos)
            grad = grad.copy()
            grad[K:2 * K] = 0.0
            return v, grad

        bounds = [(0.0, 1.0)] * (2 * K + K * K)
        for k in range(K):
            bounds[K + k] = (beta[k], beta[k])
        res = minimize(fun, x0, jac=True, method="SLSQP", bounds=bounds,
                       constraints=[{"type": "eq", "fun": lambda x: np.array([x[:K].sum() - 1.0]),
                                     "jac": lambda x: jac_a[None, :]}],
                       options={"maxiter": maxiter, "ftol": 1e-12})
        a, b, g = _unpack(res.x)
        a = np.maximum(a, 0.0)
        a = a / a.sum() if a.sum() > 0 else np.full(K, 1.0 / K)
        v = kl(c, law(a, beta, np.clip(g, 0.0, 1.0)))
        if best is None or v < best[0]:
            best = (v, a, np.clip(g, 0.0, 1.0))
    return best


def _polish(counts, crit, side, best, n_polish):
    """Push the effect out along the segment from beta to a one-point law, checking feasibility.

    beta(t) = (1 - t) beta0 + t e, with e the point mass on the helped (or hurt) type,
    so the effect is (1 - t) e0 + t: monotone in t.  Increase t in steps that halve
    when the step fails, minimizing KL over alpha and gamma at each trial.  Every
    accepted t is a law of the model in the region, so the result is an inner bound.
    """
    c = np.asarray(counts, float)
    e = np.zeros(K)
    e[HELPED if side > 0 else HURT] = 1.0
    base = np.asarray(best["beta"], float)
    warm = _pack(best["alpha"], best["beta"], best["gamma"])
    t = 0.0
    step = 0.25
    accepted = 0
    for it in range(n_polish * 6):
        tn = min(1.0, t + step)
        if tn <= t:
            break
        b = (1.0 - tn) * base + tn * e
        b = b / b.sum()
        v, a, g = _min_kl_at_beta(c, b, warm, seed=1000 * it + int(1e4 * tn), n_starts=3)
        if v <= crit + 1e-7:
            t = tn
            warm = _pack(a, b, g)
            accepted += 1
        else:
            step = step / 2.0
    a, b, g = _unpack(warm)
    p = law(a, b, g)
    v = kl(c, p)
    out = dict(best)
    out["polished"] = accepted
    if v <= crit + 1e-7 and side * effect(b) > side * best["effect"]:
        out.update(effect=effect(b), kl=v, alpha=a, beta=b, gamma=g, p=p, success=True, message="polish")
    return out


if __name__ == "__main__":
    # Model check against laws whose identified effect set is known without either solver.
    # README: pStar has UC set [-0.2, 0.8] and p4545 the two-point set {-0.8, 0}; the
    # assessment adds that (.25, .25, .25, 0, 0, 0, 0, .25) allows the effect 0 only.
    n = 200
    known = (("pStar", (.36, .01, .09, .04, .04, .09, .01, .36), "[-0.2, 0.8]"),
             ("p4545", (0, 0, .45, .05, .05, .45, 0, 0), "{-0.8, 0}"),
             ("uni", (.25, .25, .25, 0, 0, 0, 0, .25), "{0}"))
    print("A cut-off of 1e-6 at n = 200 is a region of radius about 5e-5; the effect sets")
    print("of the three laws are known independently of both region solvers.\n")
    for name, p, ref in known:
        counts = np.round(np.array(p) * n)
        lo = max_effect(counts, 1e-6, side=-1, seed=1)
        hi = max_effect(counts, 1e-6, side=1, seed=1)
        print("%-6s n=%d  NLP [%+.5f, %+.5f]  known %s  kl %.1e %.1e"
              % (name, n, lo["effect"], hi["effect"], ref, lo["kl"], hi["kl"]))
