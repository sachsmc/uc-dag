# Simulation: coverage and width of the confidence sets (card C5)

25–26 December 2026. Script: `r-pkg/inst/scripts/confint_simulation.R`;
cache: `r-pkg/inst/extdata/uc_confint_simulation.rds` (settings, seeds,
revision 8e1c740, session info). Everything below is simulated in floating
point; nothing here is proved. Reruns agree: no time limit inside the
solver, only the default node limit (`max_nodes = 4000`), per-job seeds.

## Design

Laws (cell order p000, p100, p010, p110, p001, p101, p011, p111): `pStar`;
the two-interval law (.01,.01,.44,.04,.04,.44,.01,.01); vitamin A
proportions; the quarter law (.25,.25,.25,0,0,0,0,.25), whose only
compatible effect is 0; six laws from `uc_sample_true(6, alpha_shape = 0.2,
seed = 20261225)`; and a non-UC stress law with seven cells of expected
count 2.87. No law with seven cells near 3 in UC was found: the symmetric
law is non-member in UC for every choice of the large cell (checked at
n = 200 and 1000), 12,000 UC draws give at most five such cells, and
optimisation over the parametrisation reaches six. The symmetric law is
therefore reported only as a region/rejection stress case.

n = 200, 1000, 5000; level 0.95; methods `lr`, `lr_chisq`, `box`
(R = 1000 samples, 200 solved plus every sample with the true p outside
the region) and `lr_finite` (R = 300, 100 solved). Monte Carlo SE for `lr`
at 95% is 0.0069 ≤ 0.01. Intervals use `grid_n = 0`; a separate subsample
(30 two-interval, 8 others per n) uses the full gap search (`grid_n = 21`).
Total wall time 15,490 s on 16 cores (planned 17–25 core-hours; the
quarter law and uc4 cost 15–18 s per solve).

## Identified sets at the true laws

| law | pieces | width at true p |
|---|---|---:|
| pStar | [-0.200, 0.800] | 1.000 |
| two_interval | [-0.841, -0.750], [-0.250, 0.023] | 0.364 |
| vitA | [-0.583, 0.413] | 0.995 |
| quarter | [0, 0] | 0 |
| uc1 | [-0.530, 0.429] (ate -0.003) | 0.959 |
| uc2 | [-0.134, 0.866] (ate 0.365) | 1.000 |
| uc3 | [-0.012, 0.988] (ate 0.976) | 1.000 |
| uc4 | [-0.153, 0.540] (ate 0.376) | 0.693 |
| uc5 | [-0.277, 0.723] (ate 0.300) | 1.000 |
| uc6 | [-0.408, 0.591] (ate 0.001) | 0.999 |

## Coverage of the identified set (`lr`, R = 1000)

Coverage is counted on all samples: if the true p is in the region the
set covers, so unsolved samples count as covering. `lr` covers the whole
identified set in at least 99.9% of samples in every UC setting, and
`lr_finite` in 100% (R = 300) — the acceptance criterion
(≥ 95% − 2·MCSE) holds with a wide margin everywhere.

| law | n | region cover | set cover | effect cover | mean width | width at true p |
|---|---:|---:|---:|---:|---:|---:|
| pStar | 200 | 0.972 | 1.000 | – | 1.219 | 1.000 |
| | 1000 | 0.966 | 0.999 | – | 1.100 | 1.000 |
| | 5000 | 0.973 | 1.000 | – | 1.045 | 1.000 |
| two_interval | 200 | 0.970 | 1.000 | – | 1.051 | 0.364 |
| | 1000 | 0.967 | 1.000 | – | 0.954 | 0.364 |
| | 5000 | 0.966 | 1.000 | – | 0.909 | 0.364 |
| vitA | 200 | 0.996 | 1.000 | – | 1.268 | 0.995 |
| | 1000 | 0.992 | 1.000 | – | 1.122 | 0.995 |
| | 5000 | 0.991 | 1.000 | – | 1.055 | 0.995 |
| quarter | 200 | 0.998 | 1.000 | 1.000 | 0.871 | 0 |
| | 1000 | 0.998 | 1.000 | 1.000 | 0.580 | 0 |
| | 5000 | 0.999 | 1.000 | 1.000 | 0.402 | 0 |
| uc1–uc6 | 200–5000 | 0.968–0.995 | 0.999–1.000 | 1.000 | 0.832–1.268 | 0.693–1.000 |

Minimum set coverage over all UC settings: `box` 0.997, `lr` 0.999,
`lr_chisq` 0.999, `lr_finite` 1.000. Region coverage ranges: `box`
0.952–0.991, `lr` 0.946–0.999, `lr_chisq` 0.909–0.998, `lr_finite` 1.000.
The chi-square region misses p in up to 9% of samples (rare-cell law,
n = 1000) and 6.6% (two-interval, n = 200), as in PLAN.md — yet the sets
still cover, because an outside region usually still yields an interval
over the pieces. The sets are much more conservative than the regions:
nominal 95%, observed ≥ 99.9%.

## Width: where the method is needlessly wide

Mean interval width against the width at the true p (`lr`; full method
means below):

- **two_interval.** The interval stays wide because it ignores the gap:
  0.91 at n = 5000 against 0.36 at the truth. The full gap search finds
  the gap in 30/30 samples at n = 5000 and cuts the set width to 0.55.
- **quarter.** The true set is {0} (width 0); the mean width is
  0.87 / 0.58 / 0.40 at n = 200 / 1000 / 5000, shrinking at rate
  n^(-1/4) as expected (ratios match (25)^(-1/4) = 0.45). This law is
  also the slowest (15–17 s per solve).
- **uc4.** The law with the narrowest identified set apart from
  two_interval and quarter (width 0.693 at the truth). Mean width
  1.184 at n = 200 against 0.693 (excess 0.49), 0.967 at n = 1000
  (excess 0.27), 0.832 at n = 5000 (excess 0.14): the third place
  where the method is relatively wide at small n.
- **Overall**, mean width exceeds the width at the true p by
  0.01–0.87, and shrinks with n as expected. Excluding quarter and
  two_interval, the range is 0.01–0.49, with uc4 the largest (0.49 at
  n = 200); the two excluded laws account for every excess above
  0.49 (quarter 0.87/0.58/0.40, two_interval 0.69/0.59/0.55 at
  n = 200/1000/5000).
- **Methods** (mean width over UC laws): `lr_chisq` 1.034, `lr` 1.041,
  `box` 1.065, `lr_finite` 1.100. `lr_finite` buys its 100% region
  coverage with about 6% extra width over `lr`; the box is about 2%
  wider than `lr` and never finds the gap at n ≤ 1000 (below).

## The gap (two-interval law)

Share of solved samples where the midpoint -0.5 is excluded:

| method | n = 200 | n = 1000 | n = 5000 |
|---|---:|---:|---:|
| lr | 0.010 | 0.400 | 1.000 |
| lr_chisq | 0.020 | 0.505 | 1.000 |
| box | 0.000 | 0.000 | 0.920 |
| lr_finite | 0.000 | 0.040 | 0.990 |

Full gap search (30 samples per n, `lr`): gaps found in 0/30 (n = 200),
7/30 mean 0.23 (n = 1000), 30/30 (n = 5000). At n = 1000 the 7/30 count
includes 4 unfinished searches with a gap found but not fully bracketed,
and 3 further samples are unfinished with no gap found, so a gap may
exist there undetected. Mean set width vs interval
width: 1.048/1.048, 0.905/0.955, 0.554/0.907. Set coverage 100% in all
90 gap-check samples. The box region, whose outer approximation is
coarser near the gap, misses the gap until n = 5000.

## Plug-in bounds (no allowance for sampling error)

The plug-in bounds (returned with each solve) cover the whole identified
set in at most 60% of solved samples (quarter, one setting) and in
0–43% elsewhere — reaching 0.43 for uc4 at n = 5000 (`lr_finite`),
though usually 0–20%. They cover the true effect in 100% for
uc1, uc4–uc6 at every n, in 0.990–0.995 for uc2 at n = 200 (100% at
n = 1000 and 5000), but only 89% for uc3 at n = 200 and about
50% for quarter (where the plug-in bound is NA in 40–50% of samples
because p-hat does not fit the model). Ignoring sampling error is not
viable for set coverage.

## Rejections, unfinished searches, errors

- **UC laws (main sim):** no sample rejected the model, none was
  unresolved, and 0 of 22,921 solved samples were unfinished
  (`complete = FALSE`). No solve errored (0 in every setting).
- **rare_cells (non-UC stress):** rejection share (`lr`, first 200
  solved) 0.01 / 0.27 / 0.50 at n = 200 / 1000 / 5000; unresolved =
  unfinished 0.02 / 0.11 / 0.15. Over all methods 622 rejections, 228
  unresolved, 236 of 2,440 solved unfinished. Unfinished results are
  counted here, never dropped; their intervals remain valid, only wider.
- **Gap check:** 8 of 90 two_interval samples unfinished: 7 at
  n = 1000 (samples 5, 17, 21, 22 with one gap found but not fully
  bracketed; samples 24, 27, 28 with no gap found and the search
  unfinished) and 1 at n = 5000 (sample 6, one gap found but not fully
  bracketed); all other gap-check samples complete. In the main
  simulation `complete = FALSE` for 78 (`box`), 59 (`lr`), 80
  (`lr_chisq`), 19 (`lr_finite`) solved samples — all in rare_cells.

## Verdict

`lr` and `lr_finite` meet the acceptance criterion in every UC setting
with coverage essentially 100% (≥ 99.9%): the inversion is conservative
by about five points, more than the mere region coverage would give.
The cost is visible in the two-interval law, where the *interval* is
2.5× the width at the truth at n = 5000 and only the gap search recovers
the set width (0.55), and in the quarter law, where width shrinks only
at n^(-1/4) and solves take 15–17 s. The plug-in bounds fail set
coverage outright (≤ 60%, mostly ≤ 20%), as expected. Caveats: floating
point throughout; one run, one machine; identified sets for six laws via
`uc_ate_bounds` inner ends (analytic for two_interval and quarter).
