# Project review, 25 December 2026

**Revision** `4b823d0`. **Scope:** the repository as a whole, while finishing the talk. I read the R solver, the vignettes, the Lean scope pages, the earlier reviews and the CI history. I did not rerun the R tests or the Lean build. The last `R package check` and `Project website` runs on GitHub (13 December) passed.

## Assessment

The core is in good shape: a proved characterization, a solver that states what kind of evidence it gives, and two examples that carry a paper. The two correctness problems of the 4 December review are fixed. What is missing is mostly on the applied side.

A pilot simulation for the talk (`disseminate/presentation/numerics/`) sharpens this:

- **UC bounds are usually wide.** Manski's width is always 1. The median UC width was 0.91 to 1.00 in the four designs shown, and the sign of the effect was settled in 0% to 12% of populations.
- **IV bounds fail quietly.** Of 1,350 populations drawn from UC graphs, 1,275 pass Pearl's inequalities. In 271 of those (21%; 6% to 41% by design), the Balke-Pearl interval misses the true effect.
- **Vitamin A trial.** The IV interval is [-0.195, 0.005]. Allowing X -> Z widens it to [-0.583, 0.413], against Manski's [-0.587, 0.413].

So the strongest applied message is the risk of IV analysis under X -> Z. "Sharper bounds" is the weaker one.

## Extensions, in order of value

1. **Sensitivity analysis between IV and UC.** Bound the share of units whose Z responds to X: `alpha[2] + alpha[3] <= eps`. At `eps = 0` this is the binary IV model, and at `eps = 1` it is UC. The constraint is linear in alpha, so it adds one row to the node LP in `certify.R`. It answers the question an applied reader will ask: how much X -> Z does it take to overturn my IV conclusion?
2. **Confidence statements.** Everything treats p as known. In the full-mode node LP, p enters only as the right-hand side of eight equalities. Letting p vary in a polyhedral confidence region therefore keeps each node an LP, and gives conservative confidence bounds for the effect. Plan: `review/confidence-bounds/PLAN.md`.
3. **Extra assumptions that narrow the bounds.** Monotonicity (`beta[2] = 0`, nobody is hurt) or a cap on the share hurt is also linear in the type shares.
4. **More than two levels of Y and Z.** `binary_UC_iff_cuts` already covers any finite Y and Z with binary X. Only the R package is limited to binary outcomes.
5. **Covariates and several proxies.** Averaging over covariates follows from the per-stratum sets. Two proxies change the graph and need new theory.

## Theory still open

- When does the UC interval equal Manski's? The pilot suggests this is common. A criterion in p would say in advance when the assumption is worth making.
- The two-interval formulas for the path `p_w` are certified at grid values of w and interpolated between them. The argument that the third explanation needs `w >= 1/60` is short enough to formalize.
- Lean has a disconnected set only for `p4545`, which has empty cells. A Lean proof for the full-support law at `w = 1/100` would remove the obvious objection.
- Sufficiency of the cross-ratio law on the positive anti-diagonal face is argued in the vignette but not in Lean.

## Software

- **Unfinished searches.** In the pilot, 97 of 1,484 populations did not finish within 60 s or 4,000 boxes per side, mostly sparse ones. `.uc_node_lp()` rebuilds a dense LP at every node and solves it from scratch with `lpSolve`. A solver with warm starts and bound changes, such as HiGHS, is the first thing to try.
- **Load-dependent results.** `.uc_lp()` gives each LP a 2 s limit, so a heavily loaded machine can take a different path through the search. Count such time-outs and report them in the result.
- **Version number.** The package is still 0.1.0 although its behaviour changed on 4 December. The copy installed on this machine was built on 2 December and predates the fixes, and nothing in its version shows that. Bump the version, add a `NEWS.md`, and reinstall.
- **No comparison with a general solver.** The only baseline is `exact-face-baseline.R`. A paper will need `autobounds` or inflation on the same laws.

## Repository

- There is no `LICENSE` file (`DESCRIPTION` says GPL >= 2) and no `CITATION`.
- Done since the review: the interactive tour has its own page on the website (`/tour/`), and `README.md` lists `disseminate/`.
- `skills/` is untracked and holds a folder and a zip with the same name. Track one or ignore both.

## Suggested order

The sensitivity analysis first, then confidence bounds. Together they turn a characterization into a method people can use, and both reuse the existing solver. Then run the larger width study and write the paper around the IV result.
