# Confidence sets for the average treatment effect

``` r

library(ucbinary)
```

The package can compute which effects are possible when the distribution
of the data is known
([`vignette("ate-bounds", package = "ucbinary")`](https://sachsmc.github.io/uc-dag/r/articles/ate-bounds.md)).
In practice you have a sample. This vignette shows how to go from the
counts in a sample to a set of effects that allows for sampling error.

**In short**

- [`uc_ate_confint()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_confint.md)
  takes the eight counts and returns a *confidence set* for the average
  treatment effect.
- The set can have a gap: effects in the middle that the data rule out.
- The set can be empty. Then the data reject the model.
- The sets are conservative. They are wider than they need to be.
- The method assumes a simple random sample. Do not use it for clustered
  or weighted data.

## 1. From counts to a confidence set

$`X`$ is a binary treatment, $`Y`$ a binary outcome, and $`Z`$ a third
binary variable. The *average treatment effect* is
$`P(Y(1) = 1) - P(Y(0) = 1)`$: the risk if everyone were treated minus
the risk if no one were.

The *unrelated confounding (UC) graph* allows unmeasured causes of both
$`X`$ and $`Y`$, and unmeasured causes of both $`X`$ and $`Z`$. It
assumes that these two groups of causes are independent of each other.
Treatment may affect both $`Y`$ and $`Z`$. $`Y`$ and $`Z`$ do not affect
each other. The tutorial,
[`vignette("getting-started", package = "ucbinary")`](https://sachsmc.github.io/uc-dag/r/articles/getting-started.md),
explains the graph.

The data are eight counts, one for each combination of $`X`$, $`Y`$ and
$`Z`$. The order is `p000, p100, p010, p110, p001, p101, p011, p111`,
where the digits are the values of $`x`$, $`y`$ and $`z`$. A table from
`table(x, y, z)` works too.

``` r

counts <- c(360, 10, 90, 40, 40, 90, 10, 360)
b <- uc_ate_confint(counts)
b
#> 95% confidence set for the average treatment effect of X on Y
#> Model: the unrelated confounding (UC) graph. Sample size: n = 1,000.
#> Region for p: "lr", cut-off 15.60.
#> 
#> Interval: [-0.253, 0.847]
#> Estimated bounds, without sampling error: [-0.200, 0.800]
#> 
#> No gap was found. Gaps were looked for on a grid of 21 effects, which
#>   can miss gaps.
#> A set that is not empty is no evidence for the model.
```

How to read this:

- **Interval.** The smallest and the largest effect in the 95%
  confidence set.
- **Estimated bounds.** The possible effects if the observed proportions
  were exactly the true ones. This range ignores sampling error. It is a
  range and not a single number, because the graph alone does not
  determine the effect, however large the sample is. The function
  computes its ends to about 0.001.
- **Gap.** The function looks for effects inside the interval that the
  data rule out. Here it found none.

## 2. The idea in one picture

The method has two steps.

1.  **A confidence region for the distribution.** Let $`p`$ be the eight
    true probabilities. The counts do not tell us $`p`$, but they tell
    us which values of $`p`$ are plausible. The plausible ones form a
    *confidence region*: a collection of distributions that is built to
    contain the true $`p`$ in at least 95% of samples.
2.  **All effects that go with it.** For each $`p`$ in the region, find
    the effects that the graph allows. This is the *identified set* of
    $`p`$. The confidence set is all of these effects together.

If the region contains the true $`p`$, then the confidence set contains
every effect that is possible for the true $`p`$. One of them is the
true effect. So the confidence set is right at least as often as the
region is. This also holds when the identified set has a gap.

The method is not new. Song, Guo, Chan and Richardson (2024, Section 6)
use it for the instrumental variable model, which Section 3 describes.
Here the graph is different, and the set can have gaps.

![Two panels with the same two teal bands, which merge at w = 1/60.
Left, the smaller sample: the grey strip is wide and reaches past the
point where the bands merge, so the bar on the right has no gap. Right,
the larger sample: the strip is narrower and stops before that point, so
the bar has two
pieces.](confidence-bounds_files/figure-html/picture-1.png)

From a confidence region to a confidence set. Each vertical line through
a panel is one distribution, and the bands show the effects that are
possible for it. The grey strip holds the distributions that are
plausible given the data. The bar on the right collects all effects
found inside the strip.

The picture uses an example from the vignette on bounds. The four cells
with $`Y = Z`$ have the same probability $`w`$. For small $`w`$ the
possible effects form two separate intervals. At $`w = 1/60`$ the
intervals merge. In the data, 1% of the observations fall in each of
these cells (dotted line).

- **Left, n = 800.** The plausible values of $`w`$ run from 0.0047 to
  0.0177. This includes values above $`1/60 \approx 0.0167`$, where the
  effects in the middle are possible. So the confidence set has no gap.
- **Right, n = 5,000.** The plausible values stop at 0.0128. None of
  them allows the effects in the middle, so the confidence set keeps the
  gap.

The picture is simplified. It varies one number, $`w`$. The real region
allows all eight probabilities to vary, so the real confidence sets are
wider than the bars shown here. The bands are drawn from formulas that
were certified at a grid of values of $`w`$ and interpolated between
them.

### Which distributions are plausible?

The function compares the observed proportions $`\hat p`$ with a
candidate $`p`$ by the likelihood ratio statistic
``` math
\mathrm{LR}(p) = 2 \sum_{\text{cells}} \text{count} \times \log(\hat p / p).
```
Cells with a count of zero add nothing. The statistic is zero for
$`p = \hat p`$ and grows as $`p`$ moves away. The region contains every
$`p`$ with $`\mathrm{LR}(p)`$ at or below a cut-off. Three cut-offs are
available, and one simpler region. This table is for the counts above
and a level of 95%:

| `region` | cut-off | where it comes from | interval for the effect |
|:---|:---|:---|:---|
| `"lr"` (default) | 15.6 | Smallest value that worked for every $`p`$ tried in a numerical search, plus a small margin. Not a proof. | \[-0.253, 0.847\] |
| `"lr_chisq"` | 14.1 | Usual chi-square value. Correct in large samples for a fixed $`p`$, but too small when most cells are rare. | \[-0.251, 0.845\] |
| `"lr_finite"` | 31.1 | Guo and Richardson (2021). Proved for every sample size. | \[-0.277, 0.864\] |
| `"box"` | none | A separate exact interval for each cell, with a Bonferroni correction. Proved for every sample size. | \[-0.280, 0.860\] |

The choice matters little here, because most of the width comes from
confounding and not from sampling error. Use `region = "lr_finite"` if
you need a guarantee that rests on a proof.

## 3. The same data under three models

How much we learn depends on what we assume.
[`uc_ate_confint()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_confint.md)
offers three models:

- `model = "uc"`: the UC graph. Treatment may affect $`Z`$.
- `model = "iv"`: the *instrumental variable* model. It is the UC graph
  with one more assumption: treatment does **not** affect $`Z`$.
- `model = "none"`: no assumptions about confounding.

All three start from the same region, so the results can be compared.

| model                 | estimated bounds  | 95% confidence set |
|:----------------------|:------------------|:-------------------|
| No assumptions        | \[-0.200, 0.800\] | \[-0.253, 0.847\]  |
| UC                    | \[-0.200, 0.800\] | \[-0.253, 0.847\]  |
| Instrumental variable | \[0.440, 0.640\]  | \[0.320, 0.732\]   |

- **UC and no assumptions give the same set here.** For these data the
  UC graph does not narrow the bounds. For other data it does, as in
  Section 4.
- **The instrumental variable model gives a much narrower set, and it
  excludes 0.** You would conclude that treatment raises the risk.

That conclusion can be wrong. The counts are 1,000 times the
distribution `pStar` from the vignette on bounds. `pStar` arises in a
population where treatment has **no effect** on $`Y`$ but does affect
$`Z`$. The same distribution also arises from an instrumental variable
model. So no sample, however large, can tell the two apart. The narrow
set comes from the assumption that $`X`$ does not affect $`Z`$, and the
data cannot check it here.

A confidence set allows for sampling error. It does not allow for a
wrong model.

## 4. How many observations does it take to see a gap?

In the example of Section 2, with $`w = 0.01`$, the possible effects are
\[-0.841, -0.750\] and \[-0.250, 0.023\]. If we knew the distribution,
we would know that an effect of, say, $`-0.5`$ is impossible. How large
must a sample be to show this?

The figure uses counts equal to $`n`$ times the true probabilities, so
it shows a typical sample without random noise.

![Horizontal bars for increasing sample size. The two smallest samples
give one unbroken bar. From the third on, each bar has a gap, which
grows slowly towards the true gap in the bottom
row.](confidence-bounds_files/figure-html/gap-figure-1.png)

95% confidence sets for the two-interval example at several sample
sizes. The bottom row shows the possible effects if the distribution is
known. An asterisk marks a search that did not finish: that set is valid
but can be wider than necessary.

There is no gap at n = 1,000. There is one at n = 2,000. At n = 5,000
the set is \[-0.875, -0.707\] or \[-0.355, 0.035\]. Even at n = 20,000
the gap is narrower than the true one.

Real samples vary. In the simulation of Section 6, the function found a
gap in 0 of 30 samples of 200, in 7 of 30 samples of 1,000, and in 30 of
30 samples of 5,000.

### Searches that did not finish

The function finds the set with a search that has a limit on its number
of steps. If a search reaches the limit, the result has
`complete = FALSE`, and [`print()`](https://rdrr.io/r/base/print.html)
shows a warning. The set is still valid, because everything that was not
ruled out stays in it. It can be wider than necessary, or miss a gap.
The status can be `"ok"` at the same time: `"ok"` only says that the set
is not empty.

This happened for 2 of the 8 sets in the figure. In the simulation it
happened in 7 of the 30 samples of 1,000: 4 in which a gap was found and
3 in which none was found. It also happened in 1 of the 30 samples of
5,000.

The function tests 21 effects for a gap by default, so it can also miss
narrow gaps when the search does finish. Data with a gap take longer:
the sets with a gap in the figure took between 42 and 81 seconds each,
with other jobs running on the same computer. If you only need the
interval, use `grid_n = 0`.

## 5. What does an empty set mean?

Sometimes no distribution in the region fits the model. Then the set is
empty, and the status is `"model_rejected"`. The data reject the model
at the 5% level.

``` r

uc_ate_confint(c(250, 250, 250, 0, 0, 0, 0, 250), model = "iv")
#> 95% confidence set for the average treatment effect of X on Y
#> Model: the instrumental variable (IV) model. Sample size: n = 1,000.
#> Region for p: "lr", cut-off 15.60.
#> 
#> The set is empty: no distribution in the region fits the instrumental
#>   variable (IV) model. The data reject it at the 5% level.
```

These counts fit the UC graph, but not the instrumental variable model.
An empty set does not mean “no effect”. It means that at least one
assumption is wrong: the graph, or the simple random sample. Or this is
one of the up to 5% of samples in which the region misses the true
$`p`$.

The reverse does not hold. **A set that is not empty is no evidence for
the model.** The check is weak, for two reasons.

**First, it rejects only if every plausible distribution fails to fit.**
One that fits is enough to keep the model. Take the distribution with
probabilities 0.40, 0.05, 0.05, 0.50 in the cells `p010`, `p110`,
`p001`, `p101`, and 0 in the others. It does not fit the UC graph. The
table shows how often samples from it reject the graph.

|      n | samples that reject the UC graph |
|-------:|---------------------------------:|
|  1,000 |                               0% |
|  5,000 |                               8% |
| 10,000 |                              25% |
| 20,000 |                              82% |

Each row is based on 200 simulated samples, so a percentage can be off
by up to about 7 points. All searches finished. With 1,000 observations
the check has almost no chance of finding the problem, and with 10,000
it still misses it in most samples.

What does the set look like when the model is wrong but not rejected?

|      n | 95% confidence set (counts = n times the probabilities) |
|-------:|:--------------------------------------------------------|
|  1,000 | \[-0.869, -0.716\] or \[-0.077, 0.011\]                 |
|  5,000 | \[-0.831, -0.771\] or \[-0.016, 0.004\]                 |
| 10,000 | \[-0.818, -0.783\] or \[-0.005, 0.002\]                 |
| 12,000 | \[-0.813, -0.787\] or \[-0.003, 0.002\]                 |
| 14,000 | empty                                                   |
| 20,000 | empty                                                   |

As n grows, the set shrinks to two short pieces and then vanishes. Just
before that it looks very precise. A short set can be a sign of a model
that is about to fail.

**Second, some wrong models fit perfectly.** The instrumental variable
model in Section 3 is an example. No amount of data can reject it there.

## 6. How often do the sets contain the truth?

The package comes with a stored simulation. It draws samples of 200,
1,000 and 5,000 from 10 distributions that fit the UC graph. For each
sample we ask: does the confidence set contain the *whole* identified
set of the true distribution? This is more than containing the true
effect.

There were 1,000 samples per setting, or 300 for `"lr_finite"`. If the
region contains the true $`p`$, the set contains the identified set by
the argument in Section 2. So the set was computed for all samples in
which the region missed $`p`$, and for the first 200 samples (100 for
`"lr_finite"`), which also give the widths. These runs did not look for
gaps.

| distribution | region contains p | set contains all possible effects | width, n = 200 | width, n = 1,000 | width, n = 5,000 | width, p known |
|:---|---:|---:|---:|---:|---:|---:|
| `pStar` (Section 3) | 96.6% | 99.9% | 1.219 | 1.100 | 1.045 | 1.000 |
| Two intervals (Section 4) | 96.6% | 100.0% | 1.051 | 0.954 | 0.909 | 0.364 |
| Vitamin A proportions (Section 8) | 99.1% | 100.0% | 1.268 | 1.122 | 1.055 | 0.995 |
| Only one possible effect | 99.8% | 100.0% | 0.871 | 0.580 | 0.402 | 0.000 |
| Random UC model 1 | 96.8% | 100.0% | 1.263 | 1.115 | 1.037 | 0.959 |
| Random UC model 2 | 97.6% | 100.0% | 1.187 | 1.085 | 1.038 | 1.000 |
| Random UC model 3 | 96.8% | 100.0% | 1.068 | 1.028 | 1.012 | 1.000 |
| Random UC model 4 | 97.2% | 99.9% | 1.184 | 0.967 | 0.832 | 0.693 |
| Random UC model 5 | 97.4% | 100.0% | 1.245 | 1.111 | 1.050 | 1.000 |
| Random UC model 6 | 97.3% | 100.0% | 1.268 | 1.122 | 1.055 | 0.999 |

Default region. The two percentages are the lowest over the three sample
sizes. Widths are averages of the interval (largest minus smallest
effect). For the two-interval example the last column is the total
length of the two pieces. {.table style="width:100%;"}

- **The sets are right far more often than 95%.** With the default
  region the set contained all possible effects in at least 99.9% of the
  samples in every setting. All searches in this part of the simulation
  finished.
- **The region itself is closer to its level.** It contained the true
  $`p`$ in 96.6% to 99.9% of the samples.
- **Ignoring sampling error does not work.** The estimated bounds
  contained all possible effects in at most 60% of the samples in any
  setting. Samples whose proportions do not fit the graph have no
  estimated bounds and count as misses.

This is a simulation of 10 distributions. It is not a proof for all
others. All simulated samples were simple random samples. So the vitamin
A row says nothing about the real trial, where villages were randomized
(Section 8).

The four types of region compare as follows, over the same distributions
and sample sizes:

| region | region contains p, lowest | set contains all possible effects, lowest | average width |
|:---|---:|---:|---:|
| `"lr"` | 96.6% | 99.9% | 1.041 |
| `"lr_chisq"` | 93.4% | 99.9% | 1.034 |
| `"lr_finite"` | 100.0% | 100.0% | 1.100 |
| `"box"` | 95.2% | 99.7% | 1.065 |

The simulation also has a distribution chosen to be hard for the region:
seven of the eight cells are rare. It does not fit the UC graph, so
there is no true effect to cover. There the chi-square region contained
$`p`$ in only 90.9% of the samples in the worst setting. The default
region contained it in 94.6%, which is within the random error of a
simulation with 1,000 samples. This is why the chi-square cut-off is not
the default.

## 7. Why are the sets conservative?

The region has to be right about eight probabilities at once. They sum
to one, so seven are free. An end of the interval depends on one or two
directions only. The protection in the other directions is paid for but
not used.

A rough calculation shows the price. In large samples, a region with
cut-off $`c`$ moves an ordinary end point out by about $`\sqrt{c}`$
standard errors. That is 3.95 for the default, against 1.96 for a usual
95% interval for one number. For `"lr_finite"` it is 5.57.

For some distributions the sets also shrink slowly. In the row “Only one
possible effect”, the only effect that fits the true distribution is 0.
The average width falls from 0.871 at n = 200 to 0.402 at n = 5,000.
With 25 times as many observations, the width of a usual confidence
interval falls by a factor of 5. Here it falls by a factor of 2.2.

So do not read the 95% as exact. A wide set may be wide because of the
method. Narrower valid sets would need new theory.

The model check is weak for the same reason. The region is large in
every direction, so it often still contains a distribution that fits.

## 8. A real example, as an illustration only

In a trial in Sumatra, villages were randomized to vitamin A supplements
for children. $`Z`$ is the assignment, $`X`$ is whether the child took
the supplement, and $`Y`$ is survival for 12 months. The counts are from
Balke and Pearl (1997, Table 1).

**The confidence sets below are probably too narrow.** Whole villages
were randomized, not single children. Children in one village resemble
each other, so the data carry less information than the same number of
independent children. The method ignores this. The 95% level does not
hold here. The numbers only illustrate the output.

| model | estimated bounds | 95% set, ignoring villages (probably too narrow) |
|:---|:---|:---|
| No assumptions | \[-0.587, 0.413\] | \[-0.601, 0.426\] |
| UC | \[-0.584, 0.413\] | \[-0.601, 0.426\] |
| Instrumental variable | \[-0.195, 0.005\] | \[-0.214, 0.012\] |

Vitamin A trial, 23,682 children. Illustration only. {.table}

Assignment came before treatment, so treatment cannot affect it. The
instrumental variable model is therefore the natural choice for this
trial. The other two rows show how much depends on that one assumption.
With so many children, the sets are only a little wider than the
estimated bounds. A correct analysis would have to take the villages
into account, and this package cannot do that.

## 9. Limits

- **Simple random samples only.** The observations must be independent
  draws from one population. The level does not hold for clustered,
  weighted or stratified data. With clustering the sets are too small.
- **Conservative.** See Section 7.
- **The model is taken as given.** If the graph is wrong, the set can be
  short and wrong. The model check finds only some of the problems.
- **Binary variables only.** There is no adjustment for covariates.
- **The default cut-off is not proved.** It comes from a numerical
  search for the worst distribution. `region = "lr_finite"` and
  `region = "box"` have a proof.
- **Floating-point arithmetic.** The search uses ordinary computer
  arithmetic, which rounds. So its results are numerical results and not
  proofs.

You can remove part of the last limit. With `exact = TRUE` the function
also tries to prove, in exact fractions, that no distribution in the
region has an effect outside the reported set. Here is the stored result
for the two-interval example with n = 5,000:

    #> 95% confidence set for the average treatment effect of X on Y
    #> Model: the unrelated confounding (UC) graph. Sample size: n = 5,000.
    #> Region for p: "lr", cut-off 15.60.
    #> 
    #> Interval: [-0.875, 0.035]
    #> Gap (effects ruled out): between -0.707 and -0.355
    #> Confidence set: [-0.875, -0.707] or [-0.355, 0.035]
    #> Estimated bounds, without sampling error: [-0.842, 0.023]
    #> Proved in rational arithmetic: for every distribution in the region
    #>   that fits the unrelated confounding (UC) graph, the effect is in
    #>   [-0.875, -0.707] or [-0.356, 0.035].
    #> 
    #> Gaps were looked for on a grid of 21 effects, which can miss others.
    #> A set that is not empty is no evidence for the model.

The proved set is slightly larger than the computed one, because each
proof leaves a small margin.
[`uc_check_proof()`](https://sachsmc.github.io/uc-dag/r/reference/uc_check_proof.md)
checks such proofs again. All 3 proofs of this example passed. A proof
is about the region that was computed from these counts and this
cut-off. It says nothing about the 95% level, the graph, or how the
sample was drawn.

## References

Balke, A. and Pearl, J. (1997). Bounds on treatment effects from studies
with imperfect compliance. *Journal of the American Statistical
Association*, 92, 1171–1176.

Guo, F. R. and Richardson, T. S. (2021). Chernoff-type concentration of
empirical probabilities in relative entropy. *IEEE Transactions on
Information Theory*, 67(1), 549–558.
[doi:10.1109/TIT.2020.3034539](https://doi.org/10.1109/TIT.2020.3034539).
arXiv:2003.08614.

Song, Y., Guo, F. R., Chan, K. C. G. and Richardson, T. S. (2024). The
categorical instrumental variable model: Characterization, partial
identification, and statistical inference.
[arXiv:2405.09510](https://arxiv.org/abs/2405.09510).
