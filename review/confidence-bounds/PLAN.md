# Plan: confidence bounds for the average treatment effect

25 December 2026, revised the same day after `ASSESSMENT.md`. Status: **approved, 25 December 2026.** The cards are on the Kanban board `uc-confidence-bounds`. All eight cards are released.

## Goal

`ucbinary` treats the distribution `p` of (X, Y, Z) as known. We want a function that takes the eight observed **counts** and returns a set of effects that contains the true effect with probability at least 95%. The set must allow for gaps, because the effects compatible with one `p` need not form an interval.

## Method

1. Build a 95% confidence region `C` for `p` from the counts.
2. Report every effect that is compatible with *some* `p` in `C`.

If the UC graph is right and `C` contains the true `p`, then the true effect is in the reported set. So coverage is at least that of `C`. The same argument covers the whole identified set, and any gap we report, at the same time.

- **Precedent.** Song, Guo, Chan and Richardson (arXiv:2405.09510, Section 6) do this for the IV model with a likelihood region for `p`. Their problem is convex. Ours is not, and the resulting set can have gaps. `autobounds` (Duarte et al.) also uses confidence regions for `p`.
- **Checked.** `ASSESSMENT.md` examines validity, scope and speed. The method is valid here, conservative, and fast enough for binary data with a better solver than the prototype.
- **Why not the bootstrap?** The end points are not smooth in `p`, and the set can change abruptly: in the two-interval example the gap closes at once at w = 1/60. Standard bootstrap theory does not apply there.
- **A free model check.** If no `p` in `C` fits UC, the graph is rejected at the 5% level. The check is valid but weak: not rejecting is no evidence for the graph.

## It fits the existing solver

In the node LP, the slacks already describe the realized distribution: `m = p_hat - e_plus + e_minus`. Today they are forced to zero. A region `{G m <= g}` becomes a few linear rows on the same slacks, and the search over type shares does not change.

The likelihood region is convex but curved. Tangent planes enclose it from outside, so stopping early can only make the answer wider, never wrong.

## What the probe showed

Scripts and output: `review/confidence-bounds/`. Counts are exactly `n * p`, level 95%, chi-square cut-off, target precision 0.001, floating point.

| Example | n | Known `p` | Likelihood region | Box region |
|---|---:|---|---|---|
| `pStar` (IV misses the truth) | 200 | [-0.200, 0.800] | [-0.319, 0.891] | [-0.401, 0.912] |
| | 1,000 | | [-0.250, 0.845] | [-0.279, 0.859] |
| | 10,000 | | [-0.215, 0.815] | [-0.222, 0.820] |
| Two intervals, w = 0.01 | 1,000 | [-0.841, 0.023], with a gap | [-0.899, 0.047] | [-0.905, 0.056] |
| Vitamin A | 23,682 | [-0.583, 0.413] | [-0.597, 0.425] | [-0.597, 0.424] |

- **The cost of sampling error is modest**, because the bounds are wide to begin with.
- **Gaps need data.** In the two-interval example, effects between -0.6 and -0.4 are ruled out at n = 5,000 but not at n = 2,000.
- **Speed.** On 56 random data sets (n = 1,000) this prototype took a median of 13 s and up to 239 s. A new solver took a median of 0.2 s, with 99% of 300 random data sets under about 15 s. The plan now uses the new design.
- **Cut-off.** With the chi-square value 14.07, the region can miss `p` in up to 8% of samples when most cells are rare. The value 15.6 keeps this at or below 5% in every case searched (n >= 30). The published finite-sample value is about 31. The confidence *sets* covered the identified set in about 99.9% of samples even with chi-square.

## Decisions

Settled by the user: the corrected cut-off (15.6 at 95%) is the default, and nothing is pushed to GitHub for now. Decisions 2 and 3 follow option (a), the recommendation the cards were approved with. Decisions 4 and 5 were changed as noted.

1. **Default cut-off.** (a) The corrected value (15.6 at 95%): margins 5% wider than chi-square, and 95% coverage of the region in every case searched. (b) The published finite-sample value: proved, but margins 49% wider. (c) Chi-square: familiar, but not guaranteed. All three will be available, and so will the simpler box region.
2. **What the set should cover.** (a) The whole identified set, which also covers the true effect. (b) Only the true effect. This can be narrower, but needs new theory for this model (card O2).
3. **Models.** (a) UC, IV and no assumptions, all from the same region, so that users can compare them. (b) UC only. IV costs little: it is UC with two type shares fixed at zero.
4. **Optional cards.** Settled by the user later the same day: both O1 and O2 are included, on Opus 5.6. The options were: (a) Leave O1 and O2 parked for now. (b) Include O1 (proofs in exact arithmetic). (c) Include O2 (narrower sets).
5. **Workers.** Changed by the user later the same day: C6, O1 and O2 also run on Opus 5.6. The original options were: (a) Opus 5.6 on the three cards that decide correctness (C1 to C3), as you offered; OpenRouter profiles on the rest. (b) OpenRouter throughout.

**Out of scope:** clustered, weighted or stratified samples. The method assumes a simple random sample. This matters for the vitamin A example, where whole villages were randomized: its interval above is an illustration and is probably too narrow.

## Cards

| Card | Work | Depends on | Worker |
|---|---|---|---|
| C1 | Confidence regions and cut-offs | - | `a2coder`, Opus 5.6 |
| C2 | Fast solver: two searches, with the R package `highs` | C1 | `a2coder`, Opus 5.6 |
| C3 | `uc_ate_confint()`: the user-facing function, with gaps and model check | C2 | `a2coder`, Opus 5.6 |
| C4 | Independent check against the Python solver and direct optimization | C2 | `dcoder-or` |
| C5 | Coverage simulation | C3 | `acoder-or` |
| C6 | Vignette, README and slides | C3, C4, C5 | `a2coder`, Opus 5.6 |
| O1 | Optional: exact-arithmetic certificates | C3 | `a2coder`, Opus 5.6 |
| O2 | Optional: study of narrower sets, report only | C5 | `a2coder`, Opus 5.6 |

C4 can run alongside C3. The rest is a chain, because the cards edit the same files or need the previous result.

Each card waits for the cards it depends on. Workers and reviewers commit and merge locally only.
