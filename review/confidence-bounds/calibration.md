# Calibration study: can the confidence sets be narrower? (card O2)

26 December 2026. Scripts and outputs: `calibration/` (start with its `README.md`). No package code was changed. All levels are 95%.

**Short answers**

| Question | Answer |
|---|---|
| Can the sets be narrower? | **Yes, probably.** The margins around the identified set can shrink by about 28%. |
| Is 2.71 a valid cut-off? | **No, and this is proved.** It can miss the true effect in up to 26% of samples at every n. The worst law found misses it in 45%, and misses part of the identified set in 48%. |
| What is the smallest constant that could work? | At least 5.99 (proved), and at least 7.78 to cover the whole identified set for large n (computed). |
| Does 8 work? | **In every case searched, n = 50 to 5,000.** The worst law found misses part of the identified set in 4.2% of samples. This is not proved. |
| Do the methods from the literature help? | No. Each one is invalid here, has unverified conditions, or gives wider sets. |

**Recommendation.** Implement one named alternative as an option: **the fixed cut-off 8.0 for T(d)**, for the UC model at the 95% level. Keep `lr` (15.6) as the default. Do not implement calibrated projection, subsampling, the bootstrap or split-sample ratios. Section 6 gives the expected gain and the conditions.

## 1. The question

`T(d)` is the smallest `LR(p) = 2 n KL(phat || p)` over UC laws with effect d. The set keeps d when `T(d) <= c`. The present c = 15.6 makes sure that the region contains `p`, which is more than we need. We need only one of these:

- **True effect:** `T(d0) <= c` in 95% of samples.
- **Whole identified set:** the largest T(d) over all effects compatible with `p` is at most c in 95% of samples. This is what the present method promises, so it is the target used for the recommendation.

**How T(d) was computed.** The package solver, by bisection on the critical value, is the reference. It is too slow for millions of samples, so the simulations use a fast local search (EM, `em.c`). Every EM value is the LR of an actual UC law with effect d, so it is an upper bound on T(d). EM can therefore overstate how often an effect is missed, but not understate it.

| Check of EM against the solver | Cases | Finished by the solver | EM too high | EM below the solver's lower end |
|---|---:|---:|---:|---:|
| Random laws and effects, n = 50 to 1,000 (`crosscheck.out`) | 120 | 86 | 0 | 0 |
| The 16 study laws, n = 1,000 (`simulate.out`) | 1,230 | 1,088 | 0 | 0 |

In the unfinished cases the solver's bracket is valid but wide, and it always contained the EM value.

## 2. What is proved

**A constant cut-off below 5.99 fails at every n.** Take X = Z = 0 always and Y = 1 with probability q. The effect -q is compatible (treatment prevents every event).

- With probability (1 - q)^n every Y is 0. Any UC law with effect -q has at least a share q of people with Y = 1 when untreated, so p000 is at most 1 - q. Hence T(-q) = -2 n log(1 - q).
- The probability of this sample is exactly exp(-T(-q) / 2). Choose q so that T(-q) is just above c: the effect is missed with probability close to exp(-c / 2).
- That is 25.8% for c = 2.71 and 14.7% for c = 3.84. It is below 5% only if c is at least 2 log(20) = 5.99.

**A second family is worse.** Take X = 0 always, with Y and Z independent, P(Y = 1) = theta. The identified set is [-theta, 1 - theta]. Let G be the likelihood-ratio statistic for independence in the Y by Z table, and K = 2 n KL(Y share || theta).

- At the lower end, T(-theta) = G + K if the observed share of Y is below theta, and G otherwise. Over the whole identified set the largest T is G + K.
- **Why:** setting X = 0 for everyone only raises the probability of the cells that can be observed. What remains is a law with Y and Z independent, and the effect -theta requires P(Y = 1) >= theta.
- For fixed theta and large n, G + K is chi-square with 2 degrees of freedom. So the whole set needs 5.99 even without rare cells.

When Y = 1 is rare, the limit is a Poisson sum. I evaluated it numerically on a grid (`exact-limit.out`):

| Cut-off | True effect at an end missed | Part of the identified set missed |
|---:|---:|---:|
| 2.71 | 46.9% | 53.7% |
| 3.84 | 27.9% | 33.0% |
| 5.99 | 10.1% | 11.9% |
| 7.81 | 4.1% | 4.8% |
| **8.00** | **3.7%** | **4.3%** |
| 15.6 | 0.06% | 0.08% |

The cut-off needed in this family is **7.42** for the true effect and **7.78** for the whole set. The worst case has about 7.4 to 7.8 expected people with Y = 1, split evenly over Z.

**The model check stays valid.** If no UC law is in the region, then T(d) > c for every d, including the true effect. So a cut-off that works for the true effect also gives a valid check.

## 3. Simulated distribution of T(d)

10,000 samples per law, for n = 200, 1,000 and 5,000 (`simulate.out`). The Monte Carlo standard error near 5% is 0.2 points. Selected rows for n = 1,000:

| Law and effect | Above 2.71 | Above 5.99 | Above 8 | 95% quantile |
|---|---:|---:|---:|---:|
| `pStar`, inside the set (0.3) | 0.0% | 0.0% | 0.0% | 0.00 |
| `pStar`, lower end | 4.8% | 0.7% | 0.2% | 2.57 |
| Two intervals, end at the gap (-0.75) | 4.6% | 0.6% | 0.1% | 2.57 |
| Near-gap law (w = 0.0166), end at the gap (-0.497) | 4.7% | 0.7% | 0.2% | 2.59 |
| Gap just closed (w = 1/60), effect -0.6 | 5.3% | 0.7% | 0.3% | 2.81 |
| Quarter law, its only effect | 5.4% | 0.8% | 0.2% | 2.85 |
| `p4545` (corner; two single effects), -0.8 | 26.6% | 5.0% | 1.7% | 6.00 |
| X = 0, Y rare, lower end | 23.7% | 5.5% | 2.4% | 7.15 |
| X = 0, Y rare, **whole set** | 30.5% | 7.2% | 2.9% | 7.42 |
| `pStar`, whole set | 9.6% | 1.5% | 0.5% | 3.79 |
| Two intervals, whole set | 17.5% | 2.7% | 0.8% | 4.98 |

- **Inside the identified set** T(d) is almost always 0.
- **At ordinary ends**, 2.71 is about right, as in a regular one-sided problem. Gaps and near-gaps are not the difficult cases.
- **The difficult cases are corners**: laws where empty cells force the observed table to satisfy an equation such as independence. `p4545` shows that X need not be constant and that no cell need be rare.
- For the whole set, 2.71 fails even at ordinary laws (about 10%), because both ends can fail.
- **The largest share above 8 in all 48 settings is 3.0%.**

"Whole set" here means the listed effects plus up to nine more in between.

**Large samples at a fixed law (`cone.R`).** Moving the parameters slightly, with the effect held fixed, gives an upper bound on the limit of T(d0). It is the distance from a normal vector to a cone, which is quick to simulate. Over 60,000 random parameter choices with all kinds of empty cells and deterministic types, the largest 95% quantile was 6.08 (simulation error about 0.06). That matches chi-square with 2 degrees of freedom, 5.99. I compared the bound with T(d0) itself at n = 1,000,000 for 200 laws: none was clearly above it, once two slow EM runs were continued for longer. Together with Section 2 this suggests that two dimensions, not seven, is the worst case.

## 4. Adversarial searches

A law and one compatible effect are described by 22 free numbers. Each search draws many random laws, with emphasis on empty and rare cells. It then improves the best ones by hill climbing and evaluates the winners on fresh samples. It is a local search, so **a law it did not find may exist**.

**Against 2.71** (`search-*.out`; 100,000 or 30,000 random laws, then 180 or 90 chains per setting; 10,000 fresh samples per winner). The table shows the worst laws found.

| n | Misses the true effect | Misses part of the identified set | Largest 95% quantile (true effect / set) |
|---:|---:|---:|---:|
| 50 | 39.1% | 45.8% | 6.78 / 7.20 |
| 200 | 42.3% | 48.5% | 6.93 / 7.21 |
| 1,000 | 45.3% | 46.6% | 7.10 / 7.14 |

So 2.71 undercovers clearly. The package solver was run on 150 samples from each of 15 of these laws. At the cut-offs 2.71 and 6 it confirmed 770 of the 775 misses, contradicted none, and left 5 undecided (`search-check.out`).

**Against 8** (`candidate-*.out`; 64,236 or 19,236 starting laws, then 92 chains of 400 steps; 40,000 fresh samples per winner, standard error 0.11 points). The starts include the winners above, the worst patterns of `cone.R` with some types made rare, and the second family of Section 2. The benchmark is the worst case of that family alone, from its closed form (`benchmark.out`).

| n | True effect missed: search | Benchmark | Part of the set missed: search | Benchmark |
|---:|---:|---:|---:|---:|
| 50 | 2.6% | 2.5% | 3.2% | 3.2% |
| 200 | 2.8% | 2.9% | 3.7% | 3.6% |
| 1,000 | 3.3% | 3.3% | 4.1% | 4.0% |
| 5,000 | 3.5% | 3.5% | 4.2% | 4.1% |
| Limit | | 3.7% | | 4.3% |

- **No law above 5% was found.** The search over all 22 numbers did not beat the simple family with a closed form beyond simulation error. Chains that started elsewhere, including at random laws, ended at laws of the same kind.
- **Limits.** For the whole set, the search looks at the piece of the identified set that contains the law's own effect: its two ends and two points in between. Other pieces are covered only by the simulations of Section 3. n below 50 and levels other than 95% were not searched.
- **A correction.** A first run at n = 200, 1,000 and 5,000 located the ends of the identified set too coarsely and understated the misses (3.4%, 3.6%, 3.5%). The table shows the reruns with finer ends. The searches against 2.71 for the set still use the coarser ends, so their values for the set are, if anything, too low.

## 5. The options

### Calibrated projection (Kaido, Molinari and Stoye 2019)

- **Guarantee.** Asymptotic coverage of the true effect (not of the whole identified set), uniformly over a class of distributions (their Theorem 3.1). The cut-off is a bootstrap quantile that depends on the full parameter.
- **Conditions** (their Assumptions E.1 to E.5): moments with positive variance and bounded standardized 2 + delta moments; correlations of the binding moments bounded away from singular; bounded, Lipschitz gradients of the standardized moments.
- **Do they hold here?** **Not uniformly.** Our moments are "cell share minus model probability". Their variance is zero for an empty cell, and the standardized moments and gradients are unbounded for rare cells. The conditions are plausible only if every cell probability is bounded away from zero. The worst laws of Section 4 are exactly the ones this excludes.
- **Cost.** A bootstrap of linear programs at every trial point of a 22-dimensional, non-convex problem. Their optimizer has no certified outer bound and returns an interval, so gaps would need extra work. I did not implement it.

### Subsampling

- **Guarantee.** Asymptotic, and uniform only if T at subsample size b is distributed as T at size n for every sequence of laws (Romano and Shaikh 2012, Theorem 2.1).
- **Does it hold here? No, and the failure is proved.** Take the first law of Section 2 with small q. If all Y are 0, every subsample is all 0 as well, and its T is b/n times the full T. The true effect -q is then always rejected. This has probability (1 - q)^n, which tends to 1 as q tends to 0. So the coverage can be arbitrarily close to **zero**, for any b < n.
- **Simulated** (`resample.out`, n = 1,000): misses 95% at n q = 0.05, 27% at the rare-Y law with b = 100, and 9% at the lower end of `uc3`. At most other ends it misses about 1%, so it is also needlessly wide there.
- **Cost.** With EM about 6 s per data set (100 effects, 200 resamples). With the package solver about 1.4 core-hours.

### Bootstrap at a fixed effect (not on the list, checked for comparison)

- Samples are drawn from the best-fitting law with effect d. **No theorem was found that covers this model.** Bugni, Canay and Shi (2017) have a uniform theory for profiled statistics with a different bootstrap, but their conditions also include smooth standardized moments and a growth condition on the criterion.
- **Simulated.** Close to 5% at the study laws (at most 6.1%). In a screen of 4,360 laws at n = 200, the worst ones miss **9.7%** (4,000 fresh samples, standard error 0.5 points).
- It would adapt to ordinary laws, where the cut-off could be near 2.71, and give the narrowest sets of all. But it undercovers at corners.

The chi-square cut-off with 1 degree of freedom (3.84) for one-dimensional effects, Procedure 3 of Chen, Christensen and Tamer (2018), is justified under regularity conditions. Section 2 proves that it does not hold uniformly here: 14.7% misses.

### Split-sample likelihood ratio (Wasserman, Ramdas and Balakrishnan 2020)

- **Guarantee.** At least 95% **for every n and every law**, with no regularity conditions. Fit any law p1 on one half of the data. Keep d if T(d), computed on the other half, is at most 2 log(20) + LR(p1).
- **It also covers the whole identified set**, gaps included: all compatible effects are kept as soon as the true `p` passes, which Markov's inequality gives with probability 95%.
- **Do the conditions hold?** Yes: only independent sampling is needed.
- **Cost.** The same as now. It is a likelihood region with a random cut-off, so the package solver applies directly.
- **Width.** Worse. Half of the data is lost, and the median cut-off is 16.2 on the other half. The margins are 1.15 to 1.72 times those of `lr`, and on average slightly wider than those of `lr_finite`, which is also proved. The version that averages both splits was not computed.

### A fixed, smaller cut-off for T(d)

- **Guarantee.** None proved. If 8 is large enough for all UC laws, then the whole identified set and all gaps are covered. The evidence is Sections 2 to 4.
- **Compared with 15.6.** That value also rests on a numerical search, but an easier one: 7 dimensions and an exact statistic. Here there are 22 dimensions and a statistic that is itself a minimum. The evidence for 8 is good, but weaker.
- **Cost.** The same as now: median 0.45 s per interval, against 0.40 s.

## 6. Expected gain and recommendation

30 samples for each of 14 laws and n = 200, 1,000, 5,000, all intervals from the package solver (`widths.out`). "Margin" is the width beyond the identified interval.

| | `lr` (15.6) | `lr_finite` | **Cut-off 8** | 2.71 (invalid) | Split |
|---|---:|---:|---:|---:|---:|
| Mean margin | 0.164 | 0.218 | **0.125** | 0.080 | 0.225 |
| Mean interval width | 1.037 | 1.090 | **0.998** | 0.954 | 1.097 |
| `pStar`, n = 1,000: margin | 0.099 | 0.140 | **0.071** | 0.041 | 0.149 |
| `uc4`, n = 1,000: margin | 0.270 | 0.354 | **0.204** | 0.124 | 0.361 |
| Quarter law, n = 1,000: margin | 0.583 | 0.686 | **0.499** | 0.379 | 0.677 |
| Intervals that cover the identified interval | 100% | 100% | **99.5%** | 91.1% | 100% |

- **Margins: about 28% narrower** at ordinary laws, as expected from sqrt(8 / 15.6) = 0.72. That is worth almost twice the sample size. At the quarter law, with its slow rate, the gain is 13% to 18%.
- **Whole intervals: only about 4% narrower on average**, because the identified sets are wide. For the vitamin A proportions (n = 23,682) the interval changes from [-0.600, 0.425] to [-0.596, 0.422].
- **Gaps are found with about half the data.** This is the largest practical gain. Share of samples in which the effect -0.5 is ruled out in the two-interval example:

| n | 500 | 1,000 | 1,500 | 2,000 | 3,000 |
|---|---:|---:|---:|---:|---:|
| Cut-off 15.6 | 7% | 38% | 71% | 89% | 99% |
| Cut-off 8 | 40% | 80% | 95% | 99% | 100% |

- **A stronger model check.** The subtle non-UC law of `ASSESSMENT.md` is rejected in 70% of samples at n = 10,000, against 27% at 15.6 (4% against 0.2% at n = 1,000). The UC laws tested were rejected in less than 1% (`check-cost.out`).

**Recommendation: implement the cut-off 8.0 for T(d) as an additional region type, not as the default.**

1. **Keep `lr` as the default.** Its argument is simpler and its evidence is stronger. For typical data the difference is a few hundredths.
2. **Offer the smaller cut-off** for users who look for gaps or have small samples. The solver needs no change, only another critical value.
3. **Before release:**
   - an independent repeat of the search, by someone else and with another optimizer;
   - values for 90% and 99%, and for n below 50, or an error there;
   - UC only. The IV model needs its own calibration: it has fewer laws, so its T(d) is larger.
4. **Say in the documentation** that this option does not give a confidence region for `p`. It cannot be reused for other effects or for several effects at once.

## 7. Status of the claims

| Claim | Status |
|---|---|
| Any constant cut-off below 5.99 undercovers at every n; 2.71 misses up to 25.8% | Proved |
| Closed form of T(d) in the two families of Section 2 | Proved; checked against EM and the solver in 12 samples |
| Subsampling has coverage near zero at some laws | Proved |
| The split-sample set covers the whole identified set, for every n | Proved (their theorem and the remark above) |
| A cut-off valid for the true effect gives a valid model check | Proved |
| The whole set needs a cut-off of at least 7.78 for large n | Computed in floating point, from the Poisson limit |
| 2.71 misses 45% (true effect) and 48% (set) at the worst laws found | Simulated; confirmed by the solver on samples from those laws |
| The bootstrap misses up to 9.7% | Simulated with EM |
| Gains in width | Simulated, 30 samples per setting |
| At a fixed law, the 95% quantile of T(d0) for large n is at most 5.99 | **Conjecture**, supported by 60,000 random cases |
| The cut-off 8 covers the whole identified set in 95% of samples, for all UC laws and n >= 50 | **Conjecture**, supported by the searches of Section 4 |

## References

- Bugni, Canay and Shi (2017), *Quantitative Economics* 8, 1-38.
- Chen, Christensen and Tamer (2018), *Econometrica* 86, 1965-2018.
- Kaido, Molinari and Stoye (2019), *Econometrica* 87, 1397-1432. The assumptions are quoted from arXiv:1601.00934v4.
- Romano and Shaikh (2012), *Annals of Statistics* 40, 2798-2822.
- Wasserman, Ramdas and Balakrishnan (2020), *PNAS* 117, 16880-16890; arXiv:1912.11436.
