# Assessment of the confidence region method

25 December 2026. Question: is the method of Song, Guo, Chan and Richardson (arXiv:2405.09510, Section 6) valid, broadly applicable and fast enough to use for the UC model? Scripts and outputs are in `assessment/`.

**Short answers**

| Question | Answer |
|---|---|
| Valid? | **Yes.** The proof is short and carries over to UC, gaps included. The published cut-off is guaranteed but very loose. The chi-square cut-off proposed in our plan is slightly too small in the worst case. A corrected value fixes that. |
| Broadly applicable? | **For small tables from simple random samples or independent arms, yes.** Not for clustered or weighted data, many strata, or continuous variables. |
| Fast enough? | **Yes for one data set with binary variables, with a better solver than our prototype.** Median 0.2 s, 99% within about 20 s. Three-level outcomes are too slow for now. |

## The method

Let `LR(p) = 2 n KL(phat || p)`. The region is every `p` with `LR(p) <= c`. The confidence set is every effect that the model allows for some `p` in the region.

## 1. Validity

**Why it works.** If the model is right and the true `p` is in the region, then every effect compatible with `p` is in the set. So the coverage is at least that of the region. Nothing in this step needs convexity, a smooth bound or an interval. It covers the true effect, the whole identified set, all reported gaps and several effects at once.

What has to be checked is the cut-off `c`. There are three candidates (8 cells, 95%):

| Cut-off | Value | Coverage of the region | Status |
|---|---:|---|---|
| Song et al. (Guo-Richardson bound) | 31.2 (n = 10,000) | at least 99.7% (n = 20) and 99.98% (n = 100) in our worst cases | Proved, every n |
| Chi-square, 7 df | 14.07 | down to **92%** | Correct for fixed `p` and large n, not uniformly |
| Corrected value | 15.6 | at least 95% in every case searched, n >= 30 | Numerical search, not a proof |

- **The proof of the published bound is correct.** I went through it and confirmed its two key facts in exact rational arithmetic in 90 cases. I also reproduced their Table 3: plug-in and 95% intervals from all data, and the three analyses that drop an arm. Every number agrees to the three decimals printed.
- **It is loose for a known reason.** The authors note that the bound behaves like a gamma distribution with twice the right shape. They list less conservative intervals as future work.
- **Chi-square fails when most cells are rare.** The worst case has seven cells with about 2.9 expected observations each. The region then misses `p` in 7.8% of samples however large n is. For n = 20 it is 8.4%.
- **The corrected value costs little:** margins 5% wider than chi-square, against 49% for the published bound. At n = 20 it needs to be 15.8.

**The sets are much more conservative than 95%.** The region protects seven dimensions, and we use one or two. In 33 settings (11 laws; n = 50, 200, 2,000; 20,000 samples each) the chi-square version missed part of the identified set in at most about 0.1% of samples. So the shortfall above matters for the guarantee and for the model check, and hardly for the interval.

**The price.** For an ordinary end point the margin is 3.75 standard errors (chi-square), 3.95 (corrected) or 5.6 (published), against 1.96 for a usual 95% interval.

**One claim does not carry over.** Song et al. show that their intervals approach the IV bounds at rate n^(-1/2). For UC this can fail:

- Take `p000 = p100 = p010 = p111 = 1/4`. The only compatible effect is 0. The 95% set is +/-0.28 at n = 1,000 and still +/-0.06 at n = 1,000,000: rate n^(-1/4). Three other examples follow the usual rate.
- **Reason.** Let a share 1/2 + e of people always have Z = 0, and let Z = X for the rest. Let the Y types be never 1/2 - e, helped d, always 1/2 + e - d, with d chosen so that `p010` stays at 1/4. Then d is about 2e, but `p` changes only by e^2 in two cells and 2e^2 in a third.
- **No valid method can avoid it.** If n e^4 is small, the two laws cannot be told apart from the data, while their effects differ by 2e. A set that covers both must be of order n^(-1/4) wide.

**The model check is valid but weak.** Laws inside UC were never rejected (two laws, 280 samples each, n = 30 to 10,000). A law far from UC was always rejected. The subtle one, (0, 0, .40, .05, .05, .50, 0, 0), was rejected in 0.4% of samples at n = 1,000 and 32% at n = 10,000. Not rejecting is no evidence for the graph.

**Gaps.** In the two-interval example, the middle of the gap is ruled out in 34% of samples at n = 2,000, 88% at 4,000 and 97% at 5,000.

## 2. Applicability

**Fits well**
- Any model for discrete data in which "is this effect compatible with this `p`?" can be computed: IV, UC, no assumptions, front-door type graphs.
- Independent arms with their own sample sizes, as in Song et al. The LR terms add up.
- Several effects or contrasts at once, at no extra cost in confidence.

**Does not fit, or needs care**
- **Clustered or weighted samples.** With a design effect of 2, the chi-square region misses `p` in 43% of samples instead of 5%. The slack in the method hides this for ordinary end points (0.4% missed), but the guarantee is gone. Dividing n by a design effect is a reasonable approximation, not a guarantee. The vitamin A trial randomized villages.
- **Many cells or strata.** Margins grow with the number of cells. Five strata of this model give 7.1 standard errors, twenty give 13. Adjusting for covariates by stratifying is therefore not practical.
- **Continuous variables** have to be grouped first.
- **A wrong graph.** The set can be narrow and wrong. The model check catches only gross errors.

## 3. Speed

**IV (Song et al.).** One convex problem. They report about 5 s per interval; the solver here takes 0.07 s for three.

**UC.** The problem is not convex and needs a search. Our R prototype is too slow for general use. I wrote a second, independent solver in Python (`fastci.py`, `fastci2.py`) with four changes:

1. It branches on the types of one variable only. With those fixed, the rest is a plain linear program.
2. It runs two searches, one on the Z types and one on the Y types, and shares results. They are hard on different data sets.
3. It encloses the likelihood region one cell at a time.
4. It uses HiGHS and keeps the solution between steps.

Random UC laws, sampled counts, one core:

| Solver | n | Target | Median | 90% | Slowest | Unfinished |
|---|---:|---:|---:|---:|---:|---|
| R prototype (56 data sets) | 1,000 | 0.005 | 12.8 s | 74 s | 239 s | 1 of 56 |
| New (300 data sets) | 100 | 0.005 | 0.15 s | 0.6 s | 18 s | 0 |
| | 1,000 | 0.005 | 0.19 s | 2.4 s | 19 s | 1 of 300 |
| | 10,000 | 0.005 | 0.22 s | 4.3 s | 24 s | 3 of 300 |
| | 1,000 | 0.001 | 0.33 s | 10 s | 36 s | 22 of 300 |

- An unfinished search still gives a valid set, only wider than necessary. The largest remaining gap was 0.08.
- The two solvers never contradicted each other on the 56 shared data sets. No interval in the 1,800 runs missed the true effect.
- **More levels** (28 data sets each, n = 1,000): Z with 3 or 4 levels is as easy (median 0.3 s and 0.6 s). Y with 3 levels is not: 12 of 28 finished, and 2 of 28 when Z also has 3 levels.
- For simulation studies, a second per data set is acceptable. For a bootstrap around it, it is not.

## What this changes in the plan

1. **Default cut-off:** the corrected value, not chi-square. Offer the published bound for a proved guarantee.
2. **Solver:** port the two-search method with the R package `highs`, which has the functions needed to update a problem in place. Default target 0.005.
3. **Say plainly** that the sets are conservative, that they assume simple random sampling, and that the model check is weak.
4. **Narrower sets (card O2) are worth more than expected**, because actual coverage is near 99.9%. That is a research question, and the n^(-1/4) example limits what is possible.

## What was not checked

- The corrected cut-off rests on a search over `p`, not on a proof. It was computed for 8 cells at the 95% level only.
- Coverage was simulated for 11 laws. The argument in Section 1 covers the rest, given the cut-off.
- All solver results are floating point.
- The new solver is research code: `R CMD check`, error handling and other platforms are still to be done.
