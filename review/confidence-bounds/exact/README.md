# Proofs for `uc_ate_confint(exact = TRUE)`

Scripts and output for card O1. Run them from this directory. Times were measured on a laptop with other jobs running.

| Script | What it does |
|---|---|
| `acceptance.R` | The acceptance cases of the card: the range [-0.6, -0.4], tampered proofs, the C2 reference cases, other models and regions |
| `fuzz.R <dir>` | 80 random data sets with proofs, and three ranges inside a gap. Each proof is replayed, attacked with a local optimizer, and written to `<dir>` as text |
| `check.py <dir>` | An independent checker in Python (standard library only) for the proofs written by `fuzz.R`. Output in `check.out` |
| `unchanged.R <old r-pkg>` | Compares with commit 8e1c740: old version 1 proofs replay, and results without `exact = TRUE` are identical |

## What is proved

A proof has one claim: every law of the model with its effect in a given range has `LR(p) = 2 n KL(phat || p)` above the cut-off, so it is not in the region. For the box, it is outside the box. The counts, the cut-off and the limits of the box are read as exact numbers.

Not proved: that the region has its nominal coverage (the search behind the `lr` cut-off, the chi-square approximation), that the cut-off itself was computed without rounding error, that the sample is a simple random sample, and that the effects left in the set are attained.

## How

- **Residual.** The search minimizes LR over all laws of the model with an effect in the range. A part of the search is closed when a rational lower bound on LR exceeds the cut-off. So the cut-off is not a constraint, and there are no infeasible linear programs to certify.
- **Tangents, one cell at a time.** `f(p) >= 2 x log(phat / m) + (2 n - 2 x / m) p` for each cell, for any rational `m > 0`. These follow from `log(t) <= t - 1`. The sum over cells is the tangent in the card, but separate cells give a tighter enclosure with fewer rows.
- **Logarithm.** Instead of a floating-point value with a safety margin of 1e-9, the logarithm has a rational lower bound from its series, with a bound on the remainder. No step of the check relies on floating-point accuracy.
- **Branching.** As in the floating-point solver, on the shares of the types of one variable only.
- **Leaves.** Any non-negative multipliers give a valid bound: an affine function of 32 masses that sum to 1, whose minimum is its smallest coefficient. HiGHS only proposes the multipliers.
- **Ranges.** One proof for the effects below the interval, one for those above, and one per gap, each a tenth of `gap_tol` smaller than in floating point. If that fails, the margin grows. For a rejected model, one proof for [-1, 1], or two that meet in between.
