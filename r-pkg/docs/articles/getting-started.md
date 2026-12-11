# Getting started with ucbinary

\
[`library`](https://rdrr.io/r/base/library.html)`(`[`ucbinary`](https://sachsmc.github.io/uc-dag/r/)`)`

This vignette explains what the package computes and how to read its
output. The mathematical background, the formal (Lean 4) proofs, and the
certified benchmark results are in
[`vignette("characterization", package = "ucbinary")`](https://sachsmc.github.io/uc-dag/r/articles/characterization.md).

## 1. The unrelated confounding model

Suppose $`X`$ is a binary treatment, $`Y`$ a binary outcome, and $`Z`$ a
second binary variable that is also affected by the treatment, such as a
side effect. The treatment is confounded with both, but by *different,
independent* unobserved causes: $`U_1`$ affects $`X`$ and $`Z`$, $`U_2`$
affects $`X`$ and $`Y`$, and $`U_1 \perp U_2`$. This is the unrelated
confounding (UC) graph of Evans (2012, Figure 3):

![The UC graph: U1 points to X and Z, U2 points to X and Y, X points to
Y and Z.](getting-started_files/figure-html/dag-1.png)

The graph restricts the joint population law $`p`$ of $`(X,Y,Z)`$. The
calculations below take that law as input. Substituting sample
proportions gives a result conditional on the supplied table.
Statistical inference also requires propagating sampling uncertainty in
$`p`$, for example by projecting a confidence region through the model.
See [Duarte et al.](https://pmc.ncbi.nlm.nih.gov/articles/PMC11566246/).

The package addresses two questions about $`p`$.

1.  **Membership.** Is there any structural causal model with this
    graph, with latent variables of any kind, that produces exactly
    $`p`$?
2.  **Causal bounds.** Over all such models, which values can the
    average treatment effect $`\text{ATE} = P(Y(1) = 1) - P(Y(0) = 1)`$
    take?

Both questions are harder than they look. The model is not convex:
mixing two compatible distributions can give an incompatible one. The
well-known necessary condition of Evans (2012, Theorem 4.2) is not
sufficient. The set of possible ATE values need not even be an interval
(Section 7).

## 2. Response types: piles and bins

Any such model can be rewritten in terms of **response types** (Lean:
`inUCModel_iff_inUCBilinear`). Every unit has a *Z-type*, the function
$`x \mapsto Z(x)`$, and a *Y-type*, the function $`x \mapsto Y(x)`$. A
binary function of a binary input is one of four types:

| index | $`r(0)`$ | $`r(1)`$ | as a Y-type            |
|-------|----------|----------|------------------------|
| 1     | 0        | 0        | never                  |
| 2     | 1        | 0        | hurt: $`Y(x) = 1 - x`$ |
| 3     | 0        | 1        | help: $`Y(x) = x`$     |
| 4     | 1        | 1        | always                 |

The Z-type depends only on $`U_1`$ and the Y-type only on $`U_2`$, so
the two are independent. If $`\alpha`$ is the distribution of Z-types
and $`\beta`$ that of Y-types, a unit has types $`(i, j)`$ with
probability $`\alpha_i \beta_j`$. The ATE depends only on $`\beta`$: it
is $`\beta_3 - \beta_2`$, the probability of “help” minus the
probability of “hurt”
([`uc_ate_from_beta()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_from_beta.md)).

The treatment $`X`$ may depend on both latent variables, so it may
depend on the pair of types in any way. A useful picture:

- There are 16 **piles** of probability mass, one per pair of types
  $`(i, j)`$, of sizes $`\alpha_i \beta_j`$.
- There are 8 **bins**, one per observed cell $`(x, y, z)`$, of sizes
  $`p(x, y, z)`$.
- Each pile is split between $`X = 0`$ and $`X = 1`$. The part sent to
  $`X = 0`$ lands in the bin $`(0, Y(0), Z(0))`$ determined by its
  types, and the part sent to $`X = 1`$ in the bin $`(1, Y(1), Z(1))`$.

$`p`$ is in the UC model if and only if, for some $`\alpha`$ and
$`\beta`$, the piles can be split so that every bin is filled exactly.

Here is a realization of the distribution `anti_45_45`, found by
[`uc_membership_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_membership_check.md)
(Section 4). The table lists the non-empty piles, the two bins each can
go to, and the share sent to $`X = 0`$:

\
`p`` ``<-`` `[`uc_dist`](https://sachsmc.github.io/uc-dag/r/reference/uc_dist.md)`(``p000 ``=`` ``0``, p100 ``=`` ``0``, p010 ``=`` ``0.45``, p110 ``=`` ``0.05``,`\
`             p001 ``=`` ``0.05``, p101 ``=`` ``0.45``, p011 ``=`` ``0``, p111 ``=`` ``0``)`\
`r`` ``<-`` `[`uc_membership_check`](https://sachsmc.github.io/uc-dag/r/reference/uc_membership_check.md)`(``p``)`\
`alpha`` ``<-`` ``r``$``alpha``; ``beta`` ``<-`` ``r``$``beta`\
`q_x0`` ``<-`` ``r``$``verification``$``q_x0``            ``# P(X = 0 | Z-type i, Y-type j), at index i + 4 (j - 1)`\
\
`type_name`` ``<-`` `[`c`](https://rdrr.io/r/base/c.html)`(``"never"``, ``"1 - x"``, ``"x"``, ``"always"``)`\
`r0`` ``<-`` `[`c`](https://rdrr.io/r/base/c.html)`(``0``, ``1``, ``0``, ``1``)``; ``r1`` ``<-`` `[`c`](https://rdrr.io/r/base/c.html)`(``0``, ``0``, ``1``, ``1``)``   ``# r(0) and r(1) for the four types`\
`piles`` ``<-`` `[`expand.grid`](https://rdrr.io/r/base/expand.grid.html)`(``i ``=`` ``1``:``4``, j ``=`` ``1``:``4``)`\
`piles``$``Z_type`` ``<-`` ``type_name``[``piles``$``i``]`\
`piles``$``Y_type`` ``<-`` ``type_name``[``piles``$``j``]`\
`piles``$``mass`` ``<-`` ``alpha``[``piles``$``i``]`` ``*`` ``beta``[``piles``$``j``]`\
`piles``$``bin_if_X0`` ``<-`` `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"p0%d%d"``, ``r0``[``piles``$``j``]``, ``r0``[``piles``$``i``]``)`\
`piles``$``bin_if_X1`` ``<-`` `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"p1%d%d"``, ``r1``[``piles``$``j``]``, ``r1``[``piles``$``i``]``)`\
`piles``$``share_X0`` ``<-`` ``q_x0``[``piles``$``i`` ``+`` ``4`` ``*`` ``(``piles``$``j`` ``-`` ``1``)``]`\
`piles`` ``<-`` ``piles``[``piles``$``mass`` ``>`` ``1e-12``, ``-``(``1``:``2``)``]`\
`piles`\
`#>    Z_type Y_type mass bin_if_X0 bin_if_X1 share_X0`\
`#> 5   never  1 - x 0.45      p010      p100        1`\
`#> 8  always  1 - x 0.45      p011      p101        0`\
`#> 9   never      x 0.05      p000      p110        0`\
`#> 12 always      x 0.05      p001      p111        1`

In this realization $`Z`$ is a fair coin that ignores $`X`$, the
treatment hurts 90% of units ($`Y = 1 - X`$) and helps the other 10%,
and each pile is sent entirely to one value of $`X`$. You can check that
the bins are filled exactly: for instance $`p_{010} = 0.45`$ receives
the whole pile with Z-type “never” and Y-type “hurt”
($`0.5 \times 0.9 = 0.45`$), which goes to $`X = 0`$ and so lands in the
bin $`(0, Y(0), Z(0)) = (0, 1, 0)`$.

### The cut (Hall) condition

When can the piles be split to fill the bins? Hall’s marriage theorem
(equivalently, max-flow/min-cut) gives the answer: for every choice of a
set $`E_0`$ of bins at $`X = 0`$ and a set $`E_1`$ of bins at $`X = 1`$
(sets of observed cells, not to be confused with the latent
$`U_1, U_2`$), the piles that *can only* go into $`E_0 \cup E_1`$ must
fit in them:
``` math
\sum_{\text{piles } (i,j) \text{ with both destinations in } E_0 \cup E_1} \alpha_i \beta_j \;\le\; \sum_{\text{bins in } E_0 \cup E_1} p(x, y, z).
```
There are $`2^4 \times 2^4 = 256`$ such conditions (equivalence with all
256 cuts is proved in Lean: `binary_UC_iff_cuts`). They are bilinear in
$`(\alpha, \beta)`$ and linear in $`p`$.
[`uc_build_cuts()`](https://sachsmc.github.io/uc-dag/r/reference/uc_build_cuts.md)
computes the minimal facet reduction in R using exact rational
arithmetic (`rcdd`), yielding 204 facets. Relabeling the variables gives
a group of order 64 (flipping the label of $`X`$, flipping $`Y`$ or
$`Z`$ in a single arm, and swapping $`Y`$ with $`Z`$); under it the
facets fall into 12 classes (`cuts$class12`), and under the order-16
subgroup of global flips of $`X, Y, Z`$ and the swap
$`Y \leftrightarrow Z`$, into 24 orbits (`cuts$orbit`):

\
`cuts`` ``<-`` `[`uc_build_cuts`](https://sachsmc.github.io/uc-dag/r/reference/uc_build_cuts.md)`(``)`\
[`dim`](https://rdrr.io/r/base/dim.html)`(``cuts``$``P``)``          ``# right-hand sides: which bins (cells of p)`\
`#> [1] 204   8`\
[`dim`](https://rdrr.io/r/base/dim.html)`(``cuts``$``M``)``          ``# left-hand sides: which piles (cells of alpha %o% beta)`\
`#> [1] 204  16`\
[`table`](https://rdrr.io/r/base/table.html)`(``cuts``$``orbit``)`\
`#> `\
`#>  1  2  3  4  5  6  7  8  9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 `\
`#>  8  8  8  4 16  2 16  8 16  8  4  8  8  8 16 16  8 16  4  8  4  4  4  2`\
[`table`](https://rdrr.io/r/base/table.html)`(``cuts``$``class12``)`\
`#> `\
`#>  1  2  3  4  5  6  7  8  9 10 11 12 `\
`#>  8 16 16 32  4 16  8  8 16 32 16 32`

Each row $`k`$ reads
$`\sum_{i,j} M_{k,\,i+4(j-1)}\, \alpha_i \beta_j \le \sum_c P_{k,c}\, p_c`$.
For example, the two cuts of orbit 24:

\
`show_cut`` ``<-`` ``function``(``k``)`` ``{`\
`  ``piles_k`` ``<-`` `[`which`](https://rdrr.io/r/base/which.html)`(``cuts``$``M``[``k``, ``]`` ``==`` ``1``)`\
`  ``lhs`` ``<-`` `[`paste`](https://rdrr.io/r/base/paste.html)`(`[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"a%d*b%d"``, ``(``piles_k`` ``-`` ``1``)`` `[`%%`](https://rdrr.io/r/base/Arithmetic.html)` ``4`` ``+`` ``1``, ``(``piles_k`` ``-`` ``1``)`` `[`%/%`](https://rdrr.io/r/base/Arithmetic.html)` ``4`` ``+`` ``1``)``, collapse ``=`` ``" + "``)`\
`  ``cells`` ``<-`` `[`c`](https://rdrr.io/r/base/c.html)`(``"p000"``, ``"p100"``, ``"p010"``, ``"p110"``, ``"p001"``, ``"p101"``, ``"p011"``, ``"p111"``)`\
`  ``rhs`` ``<-`` `[`paste`](https://rdrr.io/r/base/paste.html)`(``cells``[``cuts``$``P``[``k``, ``]`` ``==`` ``1``]``, collapse ``=`` ``" + "``)`\
`  `[`cat`](https://rdrr.io/r/base/cat.html)`(``lhs``, ``"<="``, ``rhs``, ``"\n"``)`\
`}`\
`for`` ``(``k`` ``in`` ``cuts``$``rows_orbit24``)`` ``show_cut``(``k``)`\
`#> a1*b1 + a2*b2 + a3*b3 + a4*b4 <= p000 + p100 + p011 + p111 `\
`#> a4*b1 + a3*b2 + a2*b3 + a1*b4 <= p010 + p110 + p001 + p101`

The first takes $`E_0`$ and $`E_1`$ to be the bins with $`y = z`$: the
piles that are forced into those bins are those where $`Y`$ and $`Z`$
have the same type, so $`P(\text{Y-type} = \text{Z-type})`$ can be at
most $`P(Y = Z)`$. The second says the same for the bins with
$`y \ne z`$, which receive for sure only the piles where the type of
$`Z`$ is the complement of the type of $`Y`$. The 8 cuts of orbit 1 are
exactly Evans’s Theorem 4.2
([`uc_evans_bounds()`](https://sachsmc.github.io/uc-dag/r/reference/uc_evans_bounds.md)).
The difficulty is the existential quantifier: $`p`$ is in the model if
*some* $`(\alpha, \beta)`$ satisfies all 204 cuts, and the cuts are not
convex in $`(\alpha, \beta)`$.

## 3. Constructing a distribution

A distribution is a numeric vector of length 8 in the order
`p000, p100, p010, p110, p001, p101, p011, p111`, where `pxyz`
$`= P(X = x, Y = y, Z = z)`$. Build one with
[`uc_dist()`](https://sachsmc.github.io/uc-dag/r/reference/uc_dist.md)
(which validates it), from a `2 x 2 x 2` array with
[`uc_dist_from_array()`](https://sachsmc.github.io/uc-dag/r/reference/uc_dist_from_array.md),
and look up cells with
[`uc_idx()`](https://sachsmc.github.io/uc-dag/r/reference/uc_idx.md):

\
`p``[`[`uc_idx`](https://sachsmc.github.io/uc-dag/r/reference/uc_idx.md)`(``x ``=`` ``0``, y ``=`` ``1``, z ``=`` ``0``)``]`\
`#> [1] 0.45`\
\
`arr`` ``<-`` `[`array`](https://rdrr.io/r/base/array.html)`(``0``, dim ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``2``, ``2``, ``2``)``)``      ``# arr[x + 1, y + 1, z + 1]`\
`arr``[``1``, ``2``, ``1``]`` ``<-`` ``0.45``; ``arr``[``2``, ``2``, ``1``]`` ``<-`` ``0.05``; ``arr``[``1``, ``1``, ``2``]`` ``<-`` ``0.05``; ``arr``[``2``, ``1``, ``2``]`` ``<-`` ``0.45`\
[`all.equal`](https://rdrr.io/r/base/all.equal.html)`(`[`uc_dist_from_array`](https://sachsmc.github.io/uc-dag/r/reference/uc_dist_from_array.md)`(``arr``)``, ``p``)`\
`#> [1] TRUE`

From data, tabulate the three variables:

\
`truth`` ``<-`` `[`uc_sample_true`](https://sachsmc.github.io/uc-dag/r/reference/uc_sample_true.md)`(``3``, alpha_shape ``=`` ``0.3``, seed ``=`` ``7``)``[[``3``]``]``   ``# a model with the UC graph`\
`n`` ``<-`` ``5000`\
`cells`` ``<-`` `[`sample`](https://rdrr.io/r/base/sample.html)`(``8``, ``n``, replace ``=`` ``TRUE``, prob ``=`` ``truth``$``p``)`\
`d`` ``<-`` `[`data.frame`](https://rdrr.io/r/base/data.frame.html)`(``x ``=`` ``(``cells`` ``-`` ``1``)`` `[`%%`](https://rdrr.io/r/base/Arithmetic.html)` ``2``, y ``=`` ``(``(``cells`` ``-`` ``1``)`` `[`%/%`](https://rdrr.io/r/base/Arithmetic.html)` ``2``)`` `[`%%`](https://rdrr.io/r/base/Arithmetic.html)` ``2``, z ``=`` ``(``cells`` ``-`` ``1``)`` `[`%/%`](https://rdrr.io/r/base/Arithmetic.html)` ``4``)`\
`tab`` ``<-`` `[`table`](https://rdrr.io/r/base/table.html)`(`[`factor`](https://rdrr.io/r/base/factor.html)`(``d``$``x``, ``0``:``1``)``, `[`factor`](https://rdrr.io/r/base/factor.html)`(``d``$``y``, ``0``:``1``)``, `[`factor`](https://rdrr.io/r/base/factor.html)`(``d``$``z``, ``0``:``1``)``)`\
`p_hat`` ``<-`` `[`uc_dist_from_array`](https://sachsmc.github.io/uc-dag/r/reference/uc_dist_from_array.md)`(``tab`` ``/`` ``n``)`\
[`round`](https://rdrr.io/r/base/Round.html)`(`[`rbind`](https://rdrr.io/r/base/cbind.html)`(``truth ``=`` ``truth``$``p``, estimate ``=`` ``p_hat``)``, ``3``)`\
`#>          p000  p100  p010  p110  p001  p101  p011  p111`\
`#> truth    0.11 0.018 0.133 0.599 0.088 0.001 0.016 0.034`\
`#> estimate 0.11 0.019 0.137 0.600 0.082 0.001 0.017 0.035`

The package treats $`p`$ as known. The empirical distribution of a
sample can fall outside the model even when the data come from it, so a
`"non_member"` verdict for an estimate is not by itself a hypothesis
test.

## 4. Checking membership

[`uc_membership_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_membership_check.md)
is the main entry point. It returns a list; the most important fields
are `status`, `certificate` and, depending on the answer, a witness or a
distance bound.

\
`r`` ``<-`` `[`uc_membership_check`](https://sachsmc.github.io/uc-dag/r/reference/uc_membership_check.md)`(``p``)`\
`r``$``status`\
`#> [1] "member"`\
`r``$``certificate`\
`#> [1] "witness"`\
`r``$``verification``[`[`c`](https://rdrr.io/r/base/c.html)`(``"cut_violation"``, ``"lp_l_inf_error"``)``]`\
`#> $cut_violation`\
`#> [1] 3.330669e-16`\
`#> `\
`#> $lp_l_inf_error`\
`#> [1] 3.330669e-16`

`anti_40_50` differs only slightly, passes Evans’s condition, and is not
in the model:

\
`p4050`` ``<-`` `[`uc_dist`](https://sachsmc.github.io/uc-dag/r/reference/uc_dist.md)`(``0``, ``0``, ``0.40``, ``0.05``, ``0.05``, ``0.50``, ``0``, ``0``)`\
[`uc_evans_bounds`](https://sachsmc.github.io/uc-dag/r/reference/uc_evans_bounds.md)`(``p4050``)``$``ok`\
`#> [1] TRUE`\
`r`` ``<-`` `[`uc_membership_check`](https://sachsmc.github.io/uc-dag/r/reference/uc_membership_check.md)`(``p4050``)`\
`r``[`[`c`](https://rdrr.io/r/base/c.html)`(``"status"``, ``"certificate"``, ``"stage"``)``]`\
`#> $status`\
`#> [1] "non_member"`\
`#> `\
`#> $certificate`\
`#> [1] "cross_ratio"`\
`#> `\
`#> $stage`\
`#> [1] "antidiag_cross_ratio:fx=0,fy0=0,fy1=0,fz0=0,fz1=0,sw=0"`

Here a closed-form certificate settled it: on this face of the simplex,
every UC distribution satisfies the cross-ratio law
$`p_{010}\,p_{001} = p_{110}\,p_{101}`$, and
$`0.40 \times 0.05 \ne 0.05 \times 0.50`$.

Most non-members need the branch-and-bound. A distribution from the
benchmark of the characterization vignette:

\
[`set.seed`](https://rdrr.io/r/base/Random.html)`(``999``)`\
`draws`` ``<-`` `[`lapply`](https://rdrr.io/r/base/lapply.html)`(``1``:``1000``, ``function``(``k``)`` ``{`` ``g`` ``<-`` `[`rgamma`](https://rdrr.io/r/stats/GammaDist.html)`(``8``, ``0.12``)``; ``g`` ``/`` `[`sum`](https://rdrr.io/r/base/sum.html)`(``g``)`` ``}``)`\
`g300`` ``<-`` ``draws``[[``300``]``]`\
[`signif`](https://rdrr.io/r/base/Round.html)`(``g300``, ``3``)`\
`#> [1] 1.26e-05 1.10e-01 4.67e-02 5.92e-03 5.54e-01 4.11e-03 7.42e-04 2.79e-01`\
`r`` ``<-`` `[`uc_membership_check`](https://sachsmc.github.io/uc-dag/r/reference/uc_membership_check.md)`(``g300``)`\
`r``[`[`c`](https://rdrr.io/r/base/c.html)`(``"status"``, ``"certificate"``, ``"distance_lb"``)``]`\
`#> $status`\
`#> [1] "non_member"`\
`#> `\
`#> $certificate`\
`#> [1] "bnb"`\
`#> `\
`#> $distance_lb`\
`#> [1] 0.0001929684`\
`r``$``budget``[`[`c`](https://rdrr.io/r/base/c.html)`(``"nodes"``, ``"lps"``, ``"seconds"``)``]`\
`#> $nodes`\
`#> [1] 65`\
`#> `\
`#> $lps`\
`#> [1] 245`\
`#> `\
`#> $seconds`\
`#> [1] 0.707`

### How the check works

[`uc_membership_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_membership_check.md)
runs three stages and stops at the first that settles the question:

1.  **Closed-form certificates**: Evans 4.2
    ([`uc_evans_bounds()`](https://sachsmc.github.io/uc-dag/r/reference/uc_evans_bounds.md)),
    the polynomial inequality `uc_k159_poly`
    ([`uc_k159_poly_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_k159_poly_check.md)),
    the cross-ratio law
    ([`uc_antidiag_cross_ratio_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_antidiag_cross_ratio_check.md)),
    and the Sihag–Patra–Pan witness
    ([`uc_spp_witness_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_spp_witness_check.md)).
    They can only refute membership.
2.  **Heuristic witness search**: a fast local search for
    $`(\alpha, \beta)`$. A candidate counts only if an explicit
    transport plan reproduces $`p`$ to within L1 distance $`10^{-10}`$,
    recomputed after the fact. A failed search proves nothing.
3.  **Spatial branch-and-bound**
    ([`uc_certify()`](https://sachsmc.github.io/uc-dag/r/reference/uc_certify.md)):
    the space of $`(\alpha, \beta)`$ is split into boxes. On each box, a
    linear program bounds the smallest possible L1 distance between
    $`p`$ and a distribution that the box can produce (McCormick
    envelopes replace $`\alpha_i \beta_j`$ by its convex hull on the
    box). Boxes whose bound is positive are discarded; the others are
    split further until a witness turns up or no box is left.

### Reading the result

| field | meaning |
|----|----|
| `status` | `"member"`, `"non_member"` or `"unknown"` (budget exhausted) |
| `in_uc` | the same as `TRUE` / `FALSE` / `NA` |
| `certificate` | `"witness"`, `"bnb"`, `"bnb_exact"`, `"evans"`, `"k159"`, `"cross_ratio"`, `"spp_w"`, or `NA` |
| `stage` | which stage decided, for example `"witness:full"` |
| `alpha`, `beta`, `verification` | the witness and its check by [`uc_verify_witness()`](https://sachsmc.github.io/uc-dag/r/reference/uc_verify_witness.md) (members) |
| `distance_lb` | lower bound on the L1 distance from $`p`$ to the model (branch-and-bound non-members) |
| `budget` | nodes, LPs and seconds used by [`uc_certify()`](https://sachsmc.github.io/uc-dag/r/reference/uc_certify.md) |

### What “certified” means

- **`"member"`** ordinarily gives a witness within L1 tolerance. Set
  `exact = TRUE, require_exact_witness = TRUE` to require exact
  attainment for the target law.
- **`"non_member"` with evidence `"floating_point_refutation"`** relies
  on floating-point LP decisions. The fast inequalities confirm proposed
  violations with rational comparisons.
- **`"non_member"` with certificate `"bnb_exact"`** uses rational
  arithmetic to verify every search-box exclusion. Pass a
  [`gmp::bigq`](https://rdrr.io/pkg/gmp/man/bigrational.html) vector to
  specify a rational law. A double input is cleaned and then
  renormalized exactly, so exact mode reads a rounded decimal by its
  binary64 values and can place it just outside the model. Exact mode
  warns about this once per session. Set `return_proof = TRUE` to retain
  the branch-and-bound proof and replay it with
  [`uc_check_proof()`](https://sachsmc.github.io/uc-dag/r/reference/uc_check_proof.md).

\
`q4050`` ``<-`` ``gmp``::`[`as.bigq`](https://rdrr.io/pkg/gmp/man/bigrational.html)`(`[`c`](https://rdrr.io/r/base/c.html)`(``"0"``, ``"0"``, ``"2/5"``, ``"1/20"``, ``"1/20"``, ``"1/2"``, ``"0"``, ``"0"``)``)`\
`r`` ``<-`` `[`uc_certify`](https://sachsmc.github.io/uc-dag/r/reference/uc_certify.md)`(``q4050``, exact ``=`` ``TRUE``, return_proof ``=`` ``TRUE``)`\
`r``[`[`c`](https://rdrr.io/r/base/c.html)`(``"status"``, ``"certificate"``, ``"distance_lb"``)``]`\
`#> $status`\
`#> [1] "non_member"`\
`#> `\
`#> $certificate`\
`#> [1] "bnb_exact"`\
`#> `\
`#> $distance_lb`\
`#> [1] 0.0015625`\
[`uc_check_proof`](https://sachsmc.github.io/uc-dag/r/reference/uc_check_proof.md)`(``r``$``proof``)`\
`#> $valid`\
`#> [1] TRUE`\
`#> `\
`#> $distance_lb`\
`#> Big Rational ('bigq') :`\
`#> [1] 9007199254705039/5764607523034234880`

- **Escalation.** A distribution whose distance to the model lies
  between $`10^{-10}`$ and $`10^{-7}`$ can be neither accepted nor
  refuted at the default tolerances, and the floating-point search ends
  with `"unknown"`.
  [`uc_membership_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_membership_check.md)
  then retries once in exact arithmetic with a $`10^{-11}`$ pruning
  threshold (`escalate = TRUE`, the default). Benchmark draw `g74` is
  such a case; it takes about 10 seconds, so here we only show its
  stored result:

\
`bench`` ``<-`` `[`readRDS`](https://rdrr.io/r/base/readRDS.html)`(`[`system.file`](https://rdrr.io/r/base/system.file.html)`(``"extdata"``, ``"uc_benchmarks.rds"``, package ``=`` ``"ucbinary"``)``)`\
`bench``$``gaps``[``bench``$``gaps``$``name`` ``==`` ``"g74"``, `[`c`](https://rdrr.io/r/base/c.html)`(``"name"``, ``"status"``, ``"certificate"``, ``"distance_lb"``)``]`\
`#>    name     status certificate distance_lb`\
`#> 49  g74 non_member   bnb_exact 2.88079e-10`

\
[`uc_membership_check`](https://sachsmc.github.io/uc-dag/r/reference/uc_membership_check.md)`(``draws``[[``74``]``]``, max_nodes ``=`` ``500L``)``                   ``# non_member, bnb_exact`\
[`uc_membership_check`](https://sachsmc.github.io/uc-dag/r/reference/uc_membership_check.md)`(``draws``[[``74``]``]``, max_nodes ``=`` ``500L``, escalate ``=`` ``FALSE``)`` ``# unknown`

## 5. Relaxations

Sometimes one wants to know which *part* of the model rules a
distribution out. The relaxation modes check only a subset of the 204
cuts and report `"passes"` / `"fails"` instead of membership:

| `mode` | cuts |
|----|----|
| `"evans_only"` | orbit 1 (8 cuts) = Evans 4.2, decided in closed form |
| `"decoupled_104"` | the 9 orbits without an $`s\,t`$ interaction term (104 cuts) |
| `"relaxation_126"` | the 104 plus orbits 24, 17, 14, 21 (126 cuts) |
| `"custom"` | the rows given in `cut_rows` |
| `"full"` | the UC model itself (default) |

Because every relaxation is implied by the model, `"fails"` implies
non-membership, but `"passes"` does not imply membership. `g300` passes
the 126-cut relaxation and Evans 4.2 yet is not in the model:

\
[`sapply`](https://rdrr.io/r/base/lapply.html)`(`[`c`](https://rdrr.io/r/base/c.html)`(``"evans_only"``, ``"decoupled_104"``, ``"relaxation_126"``, ``"full"``)``,`\
`       ``function``(``m``)`` `[`uc_membership_check`](https://sachsmc.github.io/uc-dag/r/reference/uc_membership_check.md)`(``g300``, mode ``=`` ``m``)``$``status``)`\
`#>     evans_only  decoupled_104 relaxation_126           full `\
`#>       "passes"       "passes"       "passes"   "non_member"`

With `pure = TRUE` only the cuts themselves are used (no cross-ratio or
polynomial side certificates), so the verdicts are monotone in the cut
set. For instance `pK159` passes orbits 1 and 24 together but fails once
orbit 7 is added:

\
`pK159`` ``<-`` `[`uc_dist`](https://sachsmc.github.io/uc-dag/r/reference/uc_dist.md)`(``1``/``50``, ``0``, ``0``, ``1``/``40``, ``0``, ``3``/``5``, ``71``/``200``, ``0``)`\
`o`` ``<-`` ``cuts``$``orbit`\
[`c`](https://rdrr.io/r/base/c.html)`(``orbits_1_24 ``=`` `[`uc_membership_check`](https://sachsmc.github.io/uc-dag/r/reference/uc_membership_check.md)`(``pK159``, mode ``=`` ``"custom"``, cut_rows ``=`` `[`which`](https://rdrr.io/r/base/which.html)`(``o`` `[`%in%`](https://rdrr.io/r/base/match.html)` `[`c`](https://rdrr.io/r/base/c.html)`(``1``, ``24``)``)``, pure ``=`` ``TRUE``)``$``status``,`\
`  orbits_1_7 ``=`` `[`uc_membership_check`](https://sachsmc.github.io/uc-dag/r/reference/uc_membership_check.md)`(``pK159``, mode ``=`` ``"custom"``, cut_rows ``=`` `[`which`](https://rdrr.io/r/base/which.html)`(``o`` `[`%in%`](https://rdrr.io/r/base/match.html)` `[`c`](https://rdrr.io/r/base/c.html)`(``1``, ``7``)``)``, pure ``=`` ``TRUE``)``$``status``)`\
`#> orbits_1_24  orbits_1_7 `\
`#>    "passes"     "fails"`

## 6. Bounds on the average treatment effect

For a distribution in the model, the ATE is generally not identified.
Evans’s condition gives closed-form bounds; the UC model gives sharper
ones. For the sampled model of Section 3:

\
`p_true`` ``<-`` ``truth``$``p`\
[`unlist`](https://rdrr.io/r/base/unlist.html)`(`[`uc_evans_ate_bounds`](https://sachsmc.github.io/uc-dag/r/reference/uc_evans_ate_bounds.md)`(``p_true``)``[`[`c`](https://rdrr.io/r/base/c.html)`(``"ate_lo"``, ``"ate_hi"``)``]``)`\
`#>     ate_lo     ate_hi `\
`#> -0.1683873  0.8316127`

In default mode,
[`uc_ate_bracket()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_bracket.md)
reports an `inner` value from a witness within tolerance and an `outer`
estimate from floating-point LP relaxations.

\
`up`` ``<-`` `[`uc_ate_bracket`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_bracket.md)`(``p_true``, ``"upper"``)`\
`lo`` ``<-`` `[`uc_ate_bracket`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_bracket.md)`(``p_true``, ``"lower"``)`\
[`rbind`](https://rdrr.io/r/base/cbind.html)`(``lower ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``inner ``=`` ``lo``$``inner``, outer ``=`` ``lo``$``outer``)``,`\
`      upper ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``inner ``=`` ``up``$``inner``, outer ``=`` ``up``$``outer``)``)`\
`#>             inner       outer`\
`#> lower -0.08008342 -0.08016861`\
`#> upper  0.83152616  0.83161267`\
`truth``$``ate`\
`#> [1] 0.6671084`

Here the numerical endpoints differ by less than `gap_tol` ($`10^{-4}`$)
on each side. The lower estimate is tighter than the Evans lower bound.
With `exact = TRUE`, `inner_rational` gives an attained ATE if the
solver finds a rational witness, and `outer_rational` gives a separately
verified one-sided bound if available. `outer_exact` displays that bound
numerically. Exact-mode completion requires both guarantees. The witness
value from the numerical search remains available as `inner_approx`.

[`uc_ate_feasible()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_feasible.md)
asks whether one particular ATE value is possible, and
[`uc_ate_bounds()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_bounds.md)
combines everything: it checks membership, computes both brackets, scans
a grid of ATE values in between, and tries to certify the infeasible
stretches as gaps.

## 7. A disconnected identified set

For the rational law `anti_45_45`, the Evans interval is $`[-0.8,0]`$.
Lean proves the exact UC identified set $`\{-0.8,0\}`$ in
`p4545_ate_iff`.

\
`b`` ``<-`` `[`uc_ate_bounds`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_bounds.md)`(``p``, grid_n ``=`` ``9``)`\
`b``$``evans_bounds`\
`#> [1] -0.8  0.0`\
`b``$``inner`\
`#> [1] -0.8  0.0`\
[`data.frame`](https://rdrr.io/r/base/data.frame.html)`(``delta ``=`` ``b``$``grid``, status ``=`` ``b``$``grid_status``)`\
`#>   delta     status`\
`#> 1  -0.8   feasible`\
`#> 2  -0.7 infeasible`\
`#> 3  -0.6 infeasible`\
`#> 4  -0.5 infeasible`\
`#> 5  -0.4 infeasible`\
`#> 6  -0.3 infeasible`\
`#> 7  -0.2 infeasible`\
`#> 8  -0.1 infeasible`\
`#> 9   0.0   feasible`\
`b``$``certified_gaps`\
`#> [[1]]`\
`#> [1] -0.7999 -0.0001`\
`b``$``disconnected`\
`#> [1] TRUE`

`numerical_gaps` records floating-point exclusions. `certified_gaps`
lists independently rationally verified exclusions. The `disconnected`
flag requires one such gap and rational witnesses on both sides for the
same law. If the search misses a gap, the connectedness question remains
open. Single values can be checked directly.

\
[`sapply`](https://rdrr.io/r/base/lapply.html)`(`[`c`](https://rdrr.io/r/base/c.html)`(``-``0.8``, ``-``0.4``, ``0``)``, ``function``(``delta``)`` `[`uc_ate_feasible`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_feasible.md)`(``p``, ``delta``)``$``status``)`\
`#> [1] "feasible"   "infeasible" "feasible"`

To make the gap a proof, use exact arithmetic:

\
`q4545`` ``<-`` ``gmp``::`[`as.bigq`](https://rdrr.io/pkg/gmp/man/bigrational.html)`(`[`c`](https://rdrr.io/r/base/c.html)`(``"0"``, ``"0"``, ``"9/20"``, ``"1/20"``, ``"1/20"``, ``"9/20"``, ``"0"``, ``"0"``)``)`\
[`uc_ate_gap_certify`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_gap_certify.md)`(``q4545``, ``-``0.79``, ``-``0.01``, exact ``=`` ``TRUE``)``$``status`\
`#> [1] "gap"`

## 8. Runtime expectations

Run times on a laptop depend strongly on the distribution. Distributions
well inside the model, or clearly outside it, are settled in seconds.
Distributions on or near the boundary of the model (or of the ATE range)
can take far longer, because the branch-and-bound must close a very
small gap:

| task | typical (interior) distribution | hard (boundary / near-boundary) distribution |
|----|----|----|
| first call of any solver ([`uc_build_cuts()`](https://sachsmc.github.io/uc-dag/r/reference/uc_build_cuts.md), cached afterwards) | \< 1 s | \< 1 s |
| refutation by a closed-form certificate | milliseconds | milliseconds |
| member, found by the heuristic search | 0.1 to 1 s | longer if the heuristic misses and branch-and-bound must find the witness |
| non-member by floating-point branch-and-bound | 1 to 10 s | tens of seconds to several minutes, or `max_nodes` / `time_limit` reached |
| `exact = TRUE` membership | 1 to 30 s | several minutes, or `max_nodes` / `time_limit` reached |
| near-boundary case settled by escalation (`g74`) | (not applicable) | about 10 s |
| [`uc_ate_bracket()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_bracket.md), one side | 0.2 to 5 s (exact: up to a few times longer) | tens of seconds to several minutes (one random draw took about 276 s), or `max_nodes` / `time_limit` reached |
| [`uc_ate_bounds()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_bounds.md) | 5 to 20 s, mostly the grid scan | several minutes (the same draw took about 279 s), dominated by the brackets, or `max_nodes` reached |

The historical hard example is the ninth draw of
`uc_sample_true(12, 0.35, seed = 8)`. Its bracket took 276 seconds on
one side. Set `max_nodes` to limit expansions per search and
`time_limit` to share an elapsed-time budget across the stages of a
call. Solver calls already in progress may finish after the deadline. A
budget-limited call can return `"unknown"` or `complete = FALSE`. The
latter can include partial numerical or rational bounds. The benchmark
script supports independent worker processes via `UC_BENCH_JOBS`.

## References

Evans, R. J. (2012). Graphical methods for inequality constraints in
marginalized DAGs. *IEEE International Workshop on Machine Learning for
Signal Processing*. arXiv:1209.2978.

McCormick, G. P. (1976). Computability of global solutions to factorable
nonconvex programs: Part I. Convex underestimating problems.
*Mathematical Programming*, 10, 147–175.

Neumaier, A. and Shcherbina, O. (2004). Safe bounds in linear and
mixed-integer linear programming. *Mathematical Programming*, 99,
283–296.

Sihag, S., Patra, P. and Pan, A. K. (2026). Full characterization of
classicality in minimal no-input causal network: A noise-robust witness.
arXiv:2612.00261.
