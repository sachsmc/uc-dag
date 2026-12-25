# Checks of `uc_ate_confint()`

Scripts and output for card C3. Run them from this directory with `Rscript`. All results are floating point. Times were measured on a laptop with other jobs running.

| Script | What it does |
|---|---|
| `acceptance.R` | The acceptance cases of the card, most at the default settings, with times and printed output |
| `speed.R` | The 56 data sets of `../assessment/rand1000.csv`, with and without the search for gaps. None has a gap |
| `gap-speed.R` | 24 samples from the two-interval example, without a time limit |
| `fuzz.R` | Random laws and sampled counts. If the region contains the true law, the set must contain the true effect. If the older solver for known `p` finds an effect feasible for the observed proportions, that effect must be in the set |

`fuzz.R` tried 360 cases with a limit of 60 s each. In 29 cases near the two-interval example, no law with the drawn effect was found to start from. In the other 331, 66 with a gap, neither rule was broken. 57 of the 91 cases near the two-interval example did not finish within the limit; their sets are valid but can be too wide.
