# Characterization of the Binary Unrelated Confounding (UC) Marginal Model

## 1. The Unrelated Confounding (UC) Model

The Unrelated Confounding (UC) DAG (Evans, 2012, arXiv:1209.2978, Figure
3) over observed variables $`(X, Y, Z)`$ and independent unobserved
confounders $`(U_1, U_2)`$ has edges:
``` math
U_1 \to X,\quad U_1 \to Z,\quad U_2 \to X,\quad U_2 \to Y,\quad X \to Z,\quad X \to Y,\qquad U_1 \perp\!\!\!\perp U_2.
```
Because $`X`$ has two independent latent parents $`(U_1, U_2)`$, the
model has **c-degree 2**. Linear and polyhedral characterizations such
as `meraconstraints` (c-degree $`\le 1`$), and the marginal
compatibility condition from Evans (2012, Theorem 4.2, applied to this
graph in Section 5), are necessary but **not sufficient**. The UC model
is not even convex (`ucModel_not_convex`, §3).

This vignette pairs exact Lean 4 results with numerical calculations
from `ucbinary` for the binary model $`(X,Y,Z)\in\{0,1\}^3`$. The input
$`p`$ is the joint population law. Using sample proportions as $`p`$
gives a plug-in compatibility or ATE calculation conditional on that
table. Statistical inference requires accounting for sampling
uncertainty, for example by projecting a confidence region for $`p`$
through the model. See [Duarte et
al.](https://pmc.ncbi.nlm.nih.gov/articles/PMC11566246/).

Two exact examples motivate the calculations. The law `p4545` has just
two ATE values, $`-0.8`$ and $`0`$. The full-support law `pStar` fits
both binary IV and UC. Its IV ATE set is $`[0.44,0.64]`$ and its UC set
is $`[-0.2,0.8]`$. Section 6 gives both examples.

## 2. Reduction Chain: What Lean Proves and What R Computes

Each step below states which part is proved in Lean (`sorry`-free, using
only the axioms `[propext, Classical.choice, Quot.sound]`) and which is
computed in R.

1.  **Bilinear factorization (Lean, `BilinearReduction.lean`:
    `inUCModel_iff_inUCBilinear`).** An arbitrary measurable UC
    structural causal model, with possibly uncountable latent spaces
    $`(U_1, \mu_1), (U_2, \mu_2)`$, induces $`p \in \Delta_7`$ if and
    only if there exist response-function distributions
    $`\alpha \in \Delta(\{0,1\}^{\{0,1\}})`$ for $`Z(x)`$ and
    $`\beta \in \Delta(\{0,1\}^{\{0,1\}})`$ for $`Y(x)`$, and kernels
    $`q(r_Z, r_Y) \in \Delta(\{0,1\})`$ for $`X \mid (R_Z, R_Y)`$, such
    that
    ``` math
    p(x, y, z) = \sum_{r_Z(x)=z,\, r_Y(x)=y} \alpha(r_Z)\,\beta(r_Y)\,q(r_Z, r_Y)(x).
    ```

2.  **Transport and cut equivalence (Lean, `BinaryCuts.lean`:
    `transport_exists_iff_cuts`, `binary_UC_iff_cuts`).** By Hall /
    max-flow duality on the $`4 \times 4`$ coupling table
    $`M(r_Z, r_Y) = \alpha(r_Z)\beta(r_Y)`$, a kernel $`q`$ transporting
    $`M`$ to $`p`$ exists if and only if, for all $`256`$ subset pairs
    $`(U_0, U_1)`$ of $`\{0,1\}^2`$,
    ``` math
    \sum_{(y_0, z_0) \in U_0}\sum_{(y_1, z_1) \in U_1} \alpha(z_0, z_1)\,\beta(y_0, y_1) \;\le\; \sum_{(y,z)\in U_0} p(0, y, z) + \sum_{(y,z)\in U_1} p(1, y, z).
    ```
    **R (`uc_build_cuts`).** Exact rational enumeration with `rcdd`
    gives 204 mixed facets of the lifted transport polytope in
    $`(p,M)`$. Of the other cuts, 32 are trivial and 20 are redundant.
    The 204 facets form 12 classes under the order-64
    variable-relabeling group and 24 orbits under the order-16 subgroup.
    The independent LP check verifies that these facets are irredundant
    and imply all 256 cuts in the lifted formulation. Every observed
    point mass is UC, so the observational convex hull is the whole
    simplex.

    Theorem 2 of Sihag, Patra and Pan (2026) gives the same existential
    transport characterization for binary variables. The Lean cut
    theorem covers binary treatment with arbitrary finite outcomes. It
    follows from a reduction covering arbitrary finite observed
    alphabets and arbitrary measurable latent spaces. See §2.2.

3.  **Interventional–coupling reparameterization (Lean,
    `BinaryCubeAlgebraic.lean`: `alphaOf_mem_iff`, `betaOf_mem_iff`).**
    Write $`\alpha`$ and $`\beta`$ in terms of the four interventional
    marginals $`(a_0, a_1, b_0, b_1)`$ and two counterfactual couplings
    $`(s, t)`$:
    ``` math
    \alpha = (s,\; a_1 - s,\; a_0 - s,\; 1 - a_0 - a_1 + s), \qquad \beta = (t,\; b_1 - t,\; b_0 - t,\; 1 - b_0 - b_1 + t),
    ```
    with $`s \in [\max(0, a_0 + a_1 - 1),\, \min(a_0, a_1)]`$ and
    $`t \in [\max(0, b_0 + b_1 - 1),\, \min(b_0, b_1)]`$.

4.  **Elimination of $`t`$ (Lean, `BinaryCubeElimination.lean`:
    `binary_UC_iff_5d_t_eliminated`) and of $`s`$ (R).** For fixed
    $`(a_0, a_1, b_0, b_1, s)`$ every cut is linear in $`t`$.
    Fourier–Motzkin elimination by sign-partitioning
    (`exists_Icc_linear_cuts_iff`) removes $`t`$ without divisions,
    giving an exact characterization in $`(a_0, a_1, b_0, b_1, s)`$. **R
    (`uc_exact_st_check`):** for fixed $`(a_0, a_1, b_0, b_1)`$, the
    remaining existential over $`s`$ is decided exactly (up to floating
    point) by checking the breakpoints and the roots of the pairwise
    quadratic crossings.

5.  **The 104 decoupled cuts (R).** $`104`$ of the $`204`$ cuts ($`9`$
    orbits: $`\{1, 5, 7, 9, 10, 11, 15, 16, 23\}`$, which are six of the
    twelve classes of §2.1) have no $`s \cdot t`$ term ($`D_0 = 0`$),
    and each one’s left-hand side is free of $`s`$ or free of $`t`$. The
    $`s`$ and $`t`$ bounds therefore separate. That this holds for all
    104 is computed in R. Lean provides the general separation lemmas
    (`exists_decoupled_st_iff`, `exists_decoupled_st_eliminated_iff`)
    and the 4-cut special case `uc_orbit1_orbit7_4d_necessary`, but does
    not instantiate the lemmas on the 104 cuts.

6.  **Global membership search (R, `uc_certify`).** A quantifier-free
    semialgebraic description exists in principle by real quantifier
    elimination. We have not derived a concise description. The four
    interventional marginals are the search coordinates in the witness
    heuristic. The global search uses **spatial branch-and-bound over
    the two response-type simplices** $`(\alpha,\beta)`$:

    - McCormick envelopes relax $`M = \alpha \otimes \beta`$ on each
      box, and the transport constraints are kept exactly;
    - a box whose LP needs a positive L1 residual contains no
      realization;
    - otherwise the box is split.

    The procedure returns one of three statuses:

    - `member`, with a witness: an explicit $`(\alpha, \beta, q)`$ whose
      distribution is within L1 distance $`10^{-10}`$ of $`p`$. The
      distance is computed a posteriori from the transport plan, so LP
      inaccuracy can only make acceptance stricter.
    - `non_member`, with a lower bound on the L1 distance when
      branch-and-bound produces the refutation.
    - `unknown`, when the search budget runs out.

    Branch-and-bound uses floating-point LP bounds by default (pruning
    threshold $`10^{-7}`$). Exact mode verifies pruning in rational
    arithmetic. The membership pipeline also runs fast inequality checks
    that confirm proposed violations rationally and a heuristic search
    for witnesses. After an unresolved search it can retry in exact mode
    with a threshold of $`10^{-11}`$. Failure to find a witness only
    advances the search or returns `unknown`.

\
`cuts`` ``<-`` `[`uc_build_cuts`](https://sachsmc.github.io/uc-dag/r/reference/uc_build_cuts.md)`(``)`\
[`cat`](https://rdrr.io/r/base/cat.html)`(``"Canonical mixed facets:"``, `[`nrow`](https://rdrr.io/r/base/nrow.html)`(``cuts``$``P``)``, ``"\n"``)`

    ## Canonical mixed facets: 204

\
[`cat`](https://rdrr.io/r/base/cat.html)`(``"Orbits (order 16)     :"``, `[`length`](https://rdrr.io/r/base/length.html)`(`[`unique`](https://rdrr.io/r/base/unique.html)`(``cuts``$``orbit``)``)``, ``"\n"``)`

    ## Orbits (order 16)     : 24

\
[`cat`](https://rdrr.io/r/base/cat.html)`(``"Classes (order 64)    :"``, `[`length`](https://rdrr.io/r/base/length.html)`(`[`unique`](https://rdrr.io/r/base/unique.html)`(``cuts``$``class12``)``)``, ``"\n"``)`

    ## Classes (order 64)    : 12

\
[`cat`](https://rdrr.io/r/base/cat.html)`(``"Decoupled cuts (D0=0) :"``, `[`length`](https://rdrr.io/r/base/length.html)`(``cuts``$``rows_decoupled_104``)``, ``"\n"``)`

    ## Decoupled cuts (D0=0) : 104

\
[`cat`](https://rdrr.io/r/base/cat.html)`(``"Orbit sizes:\n"``)``; `[`print`](https://rdrr.io/r/base/print.html)`(`[`table`](https://rdrr.io/r/base/table.html)`(``cuts``$``orbit``)``)`

    ## Orbit sizes:

    ## 
    ##  1  2  3  4  5  6  7  8  9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 
    ##  8  8  8  4 16  2 16  8 16  8  4  8  8  8 16 16  8 16  4  8  4  4  4  2

\
[`cat`](https://rdrr.io/r/base/cat.html)`(``"Table of D0 (s*t coefficients) across all 204 facets:\n"``)`

    ## Table of D0 (s*t coefficients) across all 204 facets:

\
[`print`](https://rdrr.io/r/base/print.html)`(`[`table`](https://rdrr.io/r/base/table.html)`(``cuts``$``D0``)``)`

    ## 
    ##  -4  -2  -1   0   1   2   4 
    ##   2  16  32 104  32  16   2

### 2.1 The 256 cuts, the variable-relabeling group and the 12 classes

Of the $`256`$ Hall cuts, $`32`$ are trivial ($`31`$ have an empty side,
and one has both sides full), $`204`$ are facets, and $`20`$ are
redundant. Every redundant cut has one side equal to all of $`P_+`$ or
all of $`P_-`$; in complement form it is a sum of Evans single-cell
bounds, and the case where the complement is a single cell is $`C30o`$,
which is Evans (2012) Theorem 4.2 itself, i.e. Orbit 1. These 20 cuts
form three classes of sizes $`8`$, $`8`$ and $`4`$ ($`C30k`$, $`C30m`$,
$`C30n`$ below). Sihag, Patra and Pan (2026) group the $`224`$
non-trivial inequalities into $`15`$ symmetry classes
$`C30a, \dots, C30o`$; twelve of those classes are the $`204`$ facets,
and the other three ($`C30k`$, $`C30m`$, $`C30n`$) are the redundant
ones.

The relabeling group is larger than the
$`\mathbb{Z}_2^3 \rtimes \mathbb{Z}_2`$ used above. Flipping $`Y`$ in a
single arm, $`Y(0) \mapsto 1 - Y(0)`$, is also a symmetry of the model,
and so is flipping $`Z`$ in a single arm. Six moves generate the full
group — flip $`Y(0)`$, flip $`Y(1)`$, flip $`Z(0)`$, flip $`Z(1)`$, flip
$`X`$, and swap $`Y \leftrightarrow Z`$ — and it has order $`64`$.
[`uc_symmetries_full()`](https://sachsmc.github.io/uc-dag/r/reference/uc_symmetries_full.md)
returns it, and
[`uc_symmetries()`](https://sachsmc.github.io/uc-dag/r/reference/uc_symmetries.md)
is its order-$`16`$ subgroup of global flips. The full group preserves
the $`256`$ cuts and the $`204`$ facets, and it maps UC distributions to
UC distributions. This is the same group of order $`64`$ used by Sihag,
Patra and Pan (2026); their $`15`$ classes $`C30a, \dots, C30o`$ are its
orbits on the $`224`$ non-trivial inequalities: twelve of them are the
facet classes below, and the other three are the redundant classes
above.

Under the full group the $`204`$ facets fall into **$`12`$ classes**
(`uc_build_cuts()$class12`), each a union of the $`24`$ orbits. The
letters $`C30a, \dots, C30o`$ are the class names used by Sihag, Patra
and Pan (2026); the correspondence is verified in
`review/sihag-patra-pan-2026/s1_structure.R`.

\
`cls`` ``<-`` `[`do.call`](https://rdrr.io/r/base/do.call.html)`(``rbind``, `[`lapply`](https://rdrr.io/r/base/lapply.html)`(`[`sort`](https://rdrr.io/r/base/sort.html)`(`[`unique`](https://rdrr.io/r/base/unique.html)`(``cuts``$``class12``)``)``, ``function``(``k``)`` ``{`\
`  ``rows`` ``<-`` `[`which`](https://rdrr.io/r/base/which.html)`(``cuts``$``class12`` ``==`` ``k``)`\
`  `[`data.frame`](https://rdrr.io/r/base/data.frame.html)`(``class ``=`` `[`as.integer`](https://rdrr.io/r/base/integer.html)`(``k``)``,`\
`             orbits ``=`` `[`paste`](https://rdrr.io/r/base/paste.html)`(`[`sort`](https://rdrr.io/r/base/sort.html)`(`[`unique`](https://rdrr.io/r/base/unique.html)`(``cuts``$``orbit``[``rows``]``)``)``, collapse ``=`` ``", "``)``,`\
`             size ``=`` `[`length`](https://rdrr.io/r/base/length.html)`(``rows``)``,`\
`             decoupled ``=`` `[`all`](https://rdrr.io/r/base/all.html)`(``cuts``$``D0``[``rows``]`` ``==`` ``0``)``)`\
`}``)``)`\
`# Sihag--Patra--Pan letter labels, keyed by the set of order-16 orbits`\
`# (correspondence verified in review/sihag-patra-pan-2026/s1_structure.R).`\
`spp`` ``<-`` `[`c`](https://rdrr.io/r/base/c.html)`(``"1"`` ``=`` ``"C30o"``, ``"2, 4, 22"`` ``=`` ``"C30l"``, ``"3, 8"`` ``=`` ``"C30j"``, ``"5, 9"`` ``=`` ``"C30i"``,`\
`         ``"6, 24"`` ``=`` ``"C30h"``, ``"7"`` ``=`` ``"C30e"``, ``"10"`` ``=`` ``"C30g"``, ``"11, 23"`` ``=`` ``"C30f"``,`\
`         ``"12, 20"`` ``=`` ``"C30c"``, ``"13, 17, 18"`` ``=`` ``"C30d"``, ``"14, 19, 21"`` ``=`` ``"C30a"``,`\
`         ``"15, 16"`` ``=`` ``"C30b"``)`\
`cls``$``label`` ``<-`` ``spp``[``cls``$``orbits``]`\
[`stopifnot`](https://rdrr.io/r/base/stopifnot.html)`(``!`[`anyNA`](https://rdrr.io/r/base/NA.html)`(``cls``$``label``)``, `[`sum`](https://rdrr.io/r/base/sum.html)`(``cls``$``size``)`` ``==`` `[`nrow`](https://rdrr.io/r/base/nrow.html)`(``cuts``$``P``)``)`\
`knitr``::`[`kable`](https://rdrr.io/pkg/knitr/man/kable.html)`(``cls``[``, `[`c`](https://rdrr.io/r/base/c.html)`(``"label"``, ``"class"``, ``"size"``, ``"orbits"``, ``"decoupled"``)``]``,`\
`             col.names ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``"SPP"``, ``"class"``, ``"size"``, ``"orbits"``, ``"decoupled"``)``,`\
`             row.names ``=`` ``FALSE``,`\
`             caption ``=`` ``"The 12 classes of the 204 facets under the order-64 relabeling group."``)`

| SPP  | class | size | orbits     | decoupled |
|:-----|------:|-----:|:-----------|:----------|
| C30o |     1 |    8 | 1          | TRUE      |
| C30l |     2 |   16 | 2, 4, 22   | FALSE     |
| C30j |     3 |   16 | 3, 8       | FALSE     |
| C30i |     4 |   32 | 5, 9       | TRUE      |
| C30h |     5 |    4 | 6, 24      | FALSE     |
| C30e |     6 |   16 | 7          | TRUE      |
| C30g |     7 |    8 | 10         | TRUE      |
| C30f |     8 |    8 | 11, 23     | TRUE      |
| C30c |     9 |   16 | 12, 20     | FALSE     |
| C30d |    10 |   32 | 13, 17, 18 | FALSE     |
| C30a |    11 |   16 | 14, 19, 21 | FALSE     |
| C30b |    12 |   32 | 15, 16     | TRUE      |

The 12 classes of the 204 facets under the order-64 relabeling group.
{.table}

Six of the twelve classes — $`C30b`$, $`C30e`$, $`C30f`$, $`C30g`$,
$`C30i`$, $`C30o`$ — are exactly the $`104`$ decoupled cuts of item 5
above. They are a union of whole classes, so being decoupled is a
property of the class. The value of $`D_0`$ is not a class invariant: a
per-arm flip acts on $`(s, t)`$ affinely, for example
$`s \mapsto a_1 - s`$, so the six coupled classes each contain cuts with
different values of $`D_0`$.

The $`126`$-cut relaxation of §5.2 is **not** closed under the full
group. It contains orbits $`24`$, $`17`$, $`14`$ and $`21`$, but not
their partners $`6`$, $`13`$, $`18`$ and $`19`$, which lie in the same
classes ($`C30h`$, $`C30d`$ and $`C30a`$). This asymmetry is a known
feature of the relaxation, whose definition is unchanged here. Closing
it under the full group adds the remaining cuts of those three classes,
giving a symmetric relaxation of 156 cuts.

### 2.2 Relation to Sihag, Patra and Pan (2026)

S. Sihag, P. Patra and A. K. Pan, *Full characterization of classicality
in minimal no-input causal network: A noise-robust witness*
(arXiv:2612.00261), is an independent, informal derivation of the same
binary characterization, together with a new witness. The relation,
claim by claim:

1.  **Their Theorem 2 is `binary_UC_iff_cuts`.** They prove that
    classicality is equivalent to the existence of response-type
    distributions $`\alpha, \beta`$ satisfying the supply–demand (Gale)
    inequalities; for binary variables their system is the same as the
    $`256`$ cut inequalities of item 2 above, cell for cell. Theirs is a
    paper proof for binary variables; here the same statement is proved
    in Lean, together with the general reduction
    `inUCModel_iff_inUCBilinear`.
2.  **$`224`$ inequalities, $`204`$ facets.** They group the $`224`$
    non-trivial inequalities into $`15`$ symmetry classes. Twenty of
    them are redundant (sums of Evans single-cell bounds), so the
    irredundant system is the $`204`$ facets of §2.1. Their class
    $`C30o`$ is Evans (2012) Theorem 4.2 (Orbit 1).
3.  **Their Theorem 1 is the witness $`W \ge 0`$.** It is a closed-form
    *necessary* condition, used in
    [`uc_membership_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_membership_check.md)
    as the fast certificate
    [`uc_spp_witness_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_spp_witness_check.md)
    (§3), and it is formalized in Lean as `uc_spp_witness_nonneg` (with
    `uc_spp_disc_nonneg` and `sppW_pointMass`). It is **not** a complete
    characterization: neither work gives a quantifier-free description
    of the model.
4.  **Variable relabelings.** The order-64 group of §2.1 preserves the
    response-type product structure. The transport graph alone admits
    additional bin permutations with corresponding permutations of its
    edges.

The verification scripts and their outputs are in
`review/sihag-patra-pan-2026/` of the source repository.

Lauand et al. study quantum nonclassicality for the same graph. Evans
places these inequalities in the broader study of finite latent-variable
margins. Inflation gives a convergent hierarchy for classical
compatibility. Duarte et al. develop general polynomial programming and
spatial branch-and-bound for discrete causal inference. The c-degree-one
result of Sachs et al. gives a complete polyhedral method for a
different scope. The UC-specific contribution here is the verified
transport reduction, its computational specialization, and the ATE
results. [Lauand et al.](https://arxiv.org/abs/2404.12790) · [Evans
2018](https://arxiv.org/abs/1501.02103) · [Navascués and
Wolfe](https://arxiv.org/abs/1707.06476) · [Duarte et
al.](https://arxiv.org/abs/2109.13471) · [Sachs et
al.](https://arxiv.org/abs/2601.11242)

## 3. Analytic Constraints Beyond Evans (2012) Theorem 4.2

| Result | Scope / Orbits | Lean 4 Theorem | What it Proves |
|----|----|----|----|
| **Evans Theorem 4.2 = Orbit 1** | Orbit `1` (`8` cuts) | `evansTheorem42_iff_evansSingleCell`, `inUCModel_implies_evansTheorem42` | Equivalent to the single-cell interventional inequalities $`p(\xi, y, z) \le P(Z(\xi)=z)\,P(Y(\xi)=y)`$ (`4` per $`\xi`$). |
| **Orbit 24 Diagonal Bound** | Orbit `24` | `uc_orbit24_diag_le` | Bounds the matching-response mass across both arms: $`\sum_r \alpha(r)\beta(r) \le p_{000} + p_{011} + p_{100} + p_{111}`$. |
| **Anti-Diagonal Cross-Ratio Law** | Full UC model (bilinear) | `antidiag_face_cross_ratio` | On the anti-diagonal face $`\{010, 001, 110, 101\}`$ with $`a,b,c,d > 0`$, UC forces $`a b = c d`$ (proved from the full bilinear model, not an orbit subset; permitted only in `full` mode by [`uc_certificate_allowed()`](https://sachsmc.github.io/uc-dag/r/reference/uc_certificate_allowed.md)). |
| **Incompleteness of Evans 4.2** | Witness `p4050` | `evansTheorem42_incomplete_for_UC` | $`p_{4050} = (0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0)`$ passes Evans 4.2 yet violates $`a b = c d`$. |
| **Non-Convexity of UC Model** | Midpoint on face | `ucModel_not_convex` | The midpoint of two UC-realizable anti-diagonal distributions violates $`a b = c d`$. |
| **Explicit `{Orbit 1, Orbit 7}` Polynomial** | Orbits `{1, 7}` (`5` cuts; exploratory IIS) | `uc_k159_poly` | Eliminates all $`6`$ latent variables from five cuts without square roots: $`p_{000} p_{110} \le U_{141} U_{143}`$ in an explicit polynomial regime. |
| **Incompleteness of `{Orbit 1, Orbit 24}`** | Witness `pK159` | `orbit24_incomplete_for_UC` | One pair $`(\alpha, \beta)`$ satisfies all 8 Orbit-1 and both Orbit-24 cuts for $`p_{K159}`$, yet $`p_{K159}`$ is not UC (refuted by `uc_k159_poly`). |
| **Singleton & `d175` `{1, 15, 17}` Cuts** | Orbits `14`, `{1, 15, 17}` | `uc_singleton_cut`, `uc_d175_cuts` | All $`16`$ singleton $`1\times 1`$ bilinear cuts, and a $`6`$-cut `{1, 15, 17}` system (exploratory IIS candidate for `d175`), as necessary conditions. |
| **Sihag–Patra–Pan Witness ($`W \ge 0`$)** | Full UC model (`64` relabelings) | `uc_spp_witness_nonneg` | Closed-form nonlinear inequality $`W = 2M(R + D - 2p_{101} - 2m) + G^2 \ge 0`$ across all $`64`$ symmetries ([`uc_spp_witness_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_spp_witness_check.md), certificate `"spp_w"`, floating-point), from Sihag, Patra & Pan (2026) Thm. 1. Proved in Lean (`BinaryCubeWitness.lean`, with the discriminant bound `uc_spp_disc_nonneg` and sharpness `sppW_pointMass`). Necessary but not complete, and derived from the full model, so permitted only in `full` mode by [`uc_certificate_allowed()`](https://sachsmc.github.io/uc-dag/r/reference/uc_certificate_allowed.md). |

## 4. Geometric Projections & Visualizations

The figures combine analytic results with results from
`inst/scripts/certify_benchmarks.R`. By default, the numerical results
come from the archived run dated 2026-12-04. The figures distinguish
rationally verified refutations, floating-point checks, and witnesses
within tolerance. For numeric inputs, rational verification concerns the
rational law supplied to the exact solver after exact renormalization.

### 4.1 2D Observable Slices: Non-Convexity and the Evans 4.2 Gap

Consider the 2D family indexed by $`(x, y) = (p_{010}, p_{101})`$ with
$`p_{001} = 0.05`$, $`p_{110} = (1 - \varepsilon - 0.05) - x - y`$, and
symmetric diagonal mass $`p_{000} = p_{111} = \varepsilon / 2`$
($`p_{100} = p_{011} = 0`$).

- On the **anti-diagonal face** ($`\varepsilon = 0`$, left panel), write
  $`(a,b,c,d)=(p_{010},p_{001},p_{110},p_{101})`$. Evans 4.2 reduces to
  $`\sqrt a+\sqrt b\le1`$ and $`\sqrt c+\sqrt d\le1`$. For
  $`a,b,c,d>0`$, UC membership is equivalent to $`ab=cd`$. Necessity is
  `antidiag_face_cross_ratio`. For sufficiency, the nonnegative table
  with rows $`(a,c)`$ and $`(d,b)`$ has rank one and total mass one. Its
  row and column marginals define independent types for $`Z`$ (constant
  $`0`$ or $`1`$) and $`Y`$ ($`1-X`$ or $`X`$). For each pair, set $`X`$
  to the arm with $`(Y,Z)`$ anti-diagonal. The four pairs produce the
  four specified masses. The midpoint between the marked compatible
  points falls off the curve and illustrates nonconvexity.
- The curve covers the open triangle. The edges require separate
  analysis. One compatible point off the curve is
  $`(a,b,c,d)=(1/4,1/20,0,7/10)`$, shown as a diamond. Take independent
  fair $`Y(0),Z(0)`$ and set $`(Y(1),Z(1))=(0,1)`$. Choose $`X=0`$ for
  all pairs with $`(Y(0),Z(0))=(1,0)`$ and one fifth of those with
  $`(Y(0),Z(0))=(0,1)`$. The rest produce cell `101`.
- The **positive-diagonal-mass slice** ($`\varepsilon = 0.08`$, right
  panel) still has $`p_{100}=p_{011}=0`$. Each plotted symbol represents
  one tested table.

![The anti-diagonal UC curve is nonconvex and omits a compatible example
on the simplex edge. The positive-diagonal-mass panel shows separate
markers for the tested grid
points.](characterization_files/figure-html/fig-slice-2d-1.png)

Observable slices in (p010, p101). Left, the Evans 4.2 region and the
exact UC curve for four positive anti-diagonal masses. The diamond is a
compatible edge example. Right, individual table evaluations on a grid.

Of the 95 sampled tables passing the Evans screen, 2 were refuted, 0
remained unknown, and 93 had witnesses within tolerance. Rational
verification is recorded for 2 of those refutations. An earlier
heuristic-only plot shaded 31 points as non-UC, and a later check found
witnesses for 29 of them (`review/independent-review-1.md`, P3). In the
archived run, the six-restart heuristic missed 30 of the grid points for
which the full search returned a witness.

### 4.2 Inside Quantifier Elimination: The $`(s, t)`$ Coupling Polytope by Orbit

For fixed interventional marginals $`(a_0, a_1, b_0, b_1)`$, the
remaining two counterfactual couplings $`(s, t)`$ lie in the rectangle
$`[\max(0, a_0 + a_1 - 1), \min(a_0, a_1)] \times [\max(0, b_0 + b_1 - 1), \min(b_0, b_1)]`$,
cut by linear inequalities from the $`24`$ symmetry orbits:

- **Orbit 7** ($`D_0 = 0`$) cuts appear as purely **vertical**
  ($`s`$-only) or **horizontal** ($`t`$-only) half-planes;
- **Orbit 24** ($`D_0 = +4`$) cuts appear as steep diagonal half-planes
  $`\sum \alpha(r)\beta(r) \le S_{\text{diag}}`$;
- **Orbit 14** ($`D_0 = -1`$) singleton cuts introduce bilinear coupling
  between $`s`$ and $`t`$.

Comparing `p_ok` (UC-realizable) with `pK159` (not UC) at one choice of
$`(a_0, a_1, b_0, b_1)`$ shows how Orbit 7 excludes `pK159` while Orbit
24 does not. At $`(0.25, 0.25, 0.20, 0.80)`$, `cut 141` forces
$`s \le -0.05 < 0`$ and `cut 143` forces $`t \ge 0.26 > 0.20`$. That
`pK159` fails for *every* $`(a_0, a_1, b_0, b_1)`$ is the content of the
Lean theorem `uc_k159_poly`.

\
`plot_st_slice`` ``<-`` ``function``(``p``, ``a0``, ``a1``, ``b0``, ``b1``, ``title_txt``, ``s_lim``, ``t_lim``)`` ``{`\
`  ``cuts`` ``<-`` `[`uc_build_cuts`](https://sachsmc.github.io/uc-dag/r/reference/uc_build_cuts.md)`(``)`\
`  ``v_st`` ``<-`` `[`c`](https://rdrr.io/r/base/c.html)`(``1``, ``-``1``, ``-``1``, ``1``)`\
`  ``al0`` ``<-`` `[`c`](https://rdrr.io/r/base/c.html)`(``0``, ``a1``, ``a0``, ``1`` ``-`` ``a0`` ``-`` ``a1``)``; ``be0`` ``<-`` `[`c`](https://rdrr.io/r/base/c.html)`(``0``, ``b1``, ``b0``, ``1`` ``-`` ``b0`` ``-`` ``b1``)`\
`  ``A0`` ``<-`` `[`as.numeric`](https://rdrr.io/r/base/numeric.html)`(``cuts``$``M`` `[`%*%`](https://rdrr.io/r/base/matmult.html)` `[`as.numeric`](https://rdrr.io/r/base/numeric.html)`(`[`outer`](https://rdrr.io/r/base/outer.html)`(``al0``, ``be0``)``)``)`\
`  ``B0`` ``<-`` `[`as.numeric`](https://rdrr.io/r/base/numeric.html)`(``cuts``$``M`` `[`%*%`](https://rdrr.io/r/base/matmult.html)` `[`as.numeric`](https://rdrr.io/r/base/numeric.html)`(`[`outer`](https://rdrr.io/r/base/outer.html)`(``v_st``, ``be0``)``)``)`\
`  ``C0`` ``<-`` `[`as.numeric`](https://rdrr.io/r/base/numeric.html)`(``cuts``$``M`` `[`%*%`](https://rdrr.io/r/base/matmult.html)` `[`as.numeric`](https://rdrr.io/r/base/numeric.html)`(`[`outer`](https://rdrr.io/r/base/outer.html)`(``al0``, ``v_st``)``)``)`\
`  ``D0`` ``<-`` `[`as.numeric`](https://rdrr.io/r/base/numeric.html)`(``cuts``$``M`` `[`%*%`](https://rdrr.io/r/base/matmult.html)` `[`as.numeric`](https://rdrr.io/r/base/numeric.html)`(`[`outer`](https://rdrr.io/r/base/outer.html)`(``v_st``, ``v_st``)``)``)`\
`  ``rhs`` ``<-`` `[`as.numeric`](https://rdrr.io/r/base/numeric.html)`(``cuts``$``P`` `[`%*%`](https://rdrr.io/r/base/matmult.html)` ``p``)`\
\
`  ``s_lo`` ``<-`` `[`max`](https://rdrr.io/r/base/Extremes.html)`(``0``, ``a0`` ``+`` ``a1`` ``-`` ``1``)``; ``s_hi`` ``<-`` `[`min`](https://rdrr.io/r/base/Extremes.html)`(``a0``, ``a1``)`\
`  ``t_lo`` ``<-`` `[`max`](https://rdrr.io/r/base/Extremes.html)`(``0``, ``b0`` ``+`` ``b1`` ``-`` ``1``)``; ``t_hi`` ``<-`` `[`min`](https://rdrr.io/r/base/Extremes.html)`(``b0``, ``b1``)`\
\
`  ``# Evaluate feasibility on a fine (s, t) grid for crisp shading of all 204 cuts + Orbit 24`\
`  ``sg`` ``<-`` `[`seq`](https://rdrr.io/r/base/seq.html)`(``s_lim``[``1``]``, ``s_lim``[``2``]``, length.out ``=`` ``160``)`\
`  ``tg`` ``<-`` `[`seq`](https://rdrr.io/r/base/seq.html)`(``t_lim``[``1``]``, ``t_lim``[``2``]``, length.out ``=`` ``160``)`\
`  ``ok_all`` ``<-`` ``ok_24`` ``<-`` `[`matrix`](https://rdrr.io/r/base/matrix.html)`(``FALSE``, `[`length`](https://rdrr.io/r/base/length.html)`(``sg``)``, `[`length`](https://rdrr.io/r/base/length.html)`(``tg``)``)`\
`  ``rows24`` ``<-`` ``cuts``$``rows_orbit24`\
`  ``for`` ``(``i`` ``in`` `[`seq_along`](https://rdrr.io/r/base/seq.html)`(``sg``)``)`` ``{`\
`    ``s`` ``<-`` ``sg``[``i``]`\
`    ``in_box_s`` ``<-`` ``(``s`` ``>=`` ``s_lo`` ``-`` ``1e-12`` ``&&`` ``s`` ``<=`` ``s_hi`` ``+`` ``1e-12``)`\
`    ``vals_all`` ``<-`` ``A0`` ``+`` ``B0`` ``*`` ``s`\
`    ``sl_all`` ``<-`` ``C0`` ``+`` ``D0`` ``*`` ``s`\
`    ``for`` ``(``j`` ``in`` `[`seq_along`](https://rdrr.io/r/base/seq.html)`(``tg``)``)`` ``{`\
`      ``t`` ``<-`` ``tg``[``j``]`\
`      ``in_box`` ``<-`` ``in_box_s`` ``&&`` ``(``t`` ``>=`` ``t_lo`` ``-`` ``1e-12`` ``&&`` ``t`` ``<=`` ``t_hi`` ``+`` ``1e-12``)`\
`      ``if`` ``(``!``in_box``)`` ``next`\
`      ``lhs`` ``<-`` ``vals_all`` ``+`` ``sl_all`` ``*`` ``t`\
`      ``if`` ``(`[`all`](https://rdrr.io/r/base/all.html)`(``lhs``[``rows24``]`` ``<=`` ``rhs``[``rows24``]`` ``+`` ``1e-12``)``)`` ``ok_24``[``i``, ``j``]`` ``<-`` ``TRUE`\
`      ``if`` ``(`[`all`](https://rdrr.io/r/base/all.html)`(``lhs`` ``<=`` ``rhs`` ``+`` ``1e-12``)``)`` ``ok_all``[``i``, ``j``]`` ``<-`` ``TRUE`\
`    ``}`\
`  ``}`\
\
`  `[`plot`](https://rdrr.io/r/graphics/plot.default.html)`(``NA``, xlim ``=`` ``s_lim``, ylim ``=`` ``t_lim``, xlab ``=`` ``"s = P(Z(0)=0, Z(1)=0)"``,`\
`       ylab ``=`` ``"t = P(Y(0)=0, Y(1)=0)"``, main ``=`` ``title_txt``)`\
`  `[`image`](https://rdrr.io/r/graphics/image.html)`(``sg``, ``tg``, `[`ifelse`](https://rdrr.io/r/base/ifelse.html)`(``ok_all``, ``2L``, `[`ifelse`](https://rdrr.io/r/base/ifelse.html)`(``ok_24``, ``1L``, ``0L``)``)``,`\
`        col ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``"#FFFFFF"``, ``"#EAEDED"``, ``"#52BE80"``)``,`\
`        breaks ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``-``0.5``, ``0.5``, ``1.5``, ``2.5``)``, add ``=`` ``TRUE``)`\
\
`  ``# Draw simplex box`\
`  `[`rect`](https://rdrr.io/r/graphics/rect.html)`(``s_lo``, ``t_lo``, ``s_hi``, ``t_hi``, border ``=`` ``"#2C3E50"``, lwd ``=`` ``2``, lty ``=`` ``1``)`\
`  ``box_lbl_y`` ``<-`` ``if`` ``(``t_hi`` ``<`` ``t_lim``[``2``]`` ``-`` ``0.04``)`` ``t_hi`` ``-`` ``0.015`` ``else`` ``t_lo`` ``+`` ``0.015`\
`  `[`text`](https://rdrr.io/r/graphics/text.html)`(``s_hi``, ``box_lbl_y``, ``"Simplex box"``, pos ``=`` ``2``, cex ``=`` ``0.75``, col ``=`` ``"#2C3E50"``, font ``=`` ``2``)`\
\
`  ``# Plot Orbit 7 vertical & horizontal lines (label only primary cuts 141, 143 cleanly)`\
`  ``for`` ``(``k`` ``in`` `[`which`](https://rdrr.io/r/base/which.html)`(``cuts``$``orbit`` ``==`` ``7L``)``)`` ``{`\
`    ``if`` ``(`[`abs`](https://rdrr.io/r/base/MathFun.html)`(``B0``[``k``]``)`` ``>`` ``1e-9`` ``&&`` `[`abs`](https://rdrr.io/r/base/MathFun.html)`(``C0``[``k``]``)`` ``<`` ``1e-9``)`` ``{`\
`      ``sv`` ``<-`` ``(``rhs``[``k``]`` ``-`` ``A0``[``k``]``)`` ``/`` ``B0``[``k``]`\
`      ``if`` ``(``sv`` ``>=`` ``s_lim``[``1``]`` ``-`` ``0.02`` ``&&`` ``sv`` ``<=`` ``s_lim``[``2``]`` ``+`` ``0.02``)`` ``{`\
`        `[`abline`](https://rdrr.io/r/graphics/abline.html)`(``v ``=`` ``sv``, col ``=`` ``"#C0392B"``, lwd ``=`` `[`ifelse`](https://rdrr.io/r/base/ifelse.html)`(``k`` ``==`` ``141``, ``2.4``, ``1.2``)``, lty ``=`` `[`ifelse`](https://rdrr.io/r/base/ifelse.html)`(``k`` ``==`` ``141``, ``1``, ``2``)``)`\
`        ``if`` ``(``k`` ``==`` ``141``)`` `[`text`](https://rdrr.io/r/graphics/text.html)`(``sv``, ``t_lim``[``1``]`` ``+`` ``0.015``, ``"O7 c141"``, pos ``=`` ``4``, cex ``=`` ``0.75``, col ``=`` ``"#C0392B"``, font ``=`` ``2``)`\
`      ``}`\
`    ``}`\
`    ``if`` ``(`[`abs`](https://rdrr.io/r/base/MathFun.html)`(``C0``[``k``]``)`` ``>`` ``1e-9`` ``&&`` `[`abs`](https://rdrr.io/r/base/MathFun.html)`(``B0``[``k``]``)`` ``<`` ``1e-9``)`` ``{`\
`      ``tv`` ``<-`` ``(``rhs``[``k``]`` ``-`` ``A0``[``k``]``)`` ``/`` ``C0``[``k``]`\
`      ``if`` ``(``tv`` ``>=`` ``t_lim``[``1``]`` ``-`` ``0.02`` ``&&`` ``tv`` ``<=`` ``t_lim``[``2``]`` ``+`` ``0.02``)`` ``{`\
`        `[`abline`](https://rdrr.io/r/graphics/abline.html)`(``h ``=`` ``tv``, col ``=`` ``"#D35400"``, lwd ``=`` `[`ifelse`](https://rdrr.io/r/base/ifelse.html)`(``k`` ``==`` ``143``, ``2.4``, ``1.2``)``, lty ``=`` `[`ifelse`](https://rdrr.io/r/base/ifelse.html)`(``k`` ``==`` ``143``, ``1``, ``2``)``)`\
`        ``if`` ``(``k`` ``==`` ``143``)`` `[`text`](https://rdrr.io/r/graphics/text.html)`(``s_lim``[``1``]`` ``+`` ``0.005``, ``tv`` ``+`` ``0.01``, ``"O7 c143"``, pos ``=`` ``4``, cex ``=`` ``0.75``, col ``=`` ``"#D35400"``, font ``=`` ``2``)`\
`      ``}`\
`    ``}`\
`  ``}`\
\
`  ``# Plot Orbit 24 boundary contours`\
`  ``for`` ``(``k`` ``in`` ``rows24``)`` ``{`\
`    ``zz`` ``<-`` `[`outer`](https://rdrr.io/r/base/outer.html)`(``sg``, ``tg``, ``function``(``s``, ``t``)`` ``A0``[``k``]`` ``+`` ``B0``[``k``]``*``s`` ``+`` ``(``C0``[``k``]`` ``+`` ``D0``[``k``]``*``s``)``*``t`` ``-`` ``rhs``[``k``]``)`\
`    `[`contour`](https://rdrr.io/r/graphics/contour.html)`(``sg``, ``tg``, ``zz``, levels ``=`` ``0``, add ``=`` ``TRUE``, col ``=`` ``"#2980B9"``, lwd ``=`` ``1.8``, lty ``=`` ``3``, drawlabels ``=`` ``FALSE``)`\
`  ``}`\
\
`  ``# Plot representative Orbit 14 contour (cut 22 or 44)`\
`  ``for`` ``(``k`` ``in`` ``cuts``$``rows_orbit14``[``1``:``2``]``)`` ``{`\
`    ``zz`` ``<-`` `[`outer`](https://rdrr.io/r/base/outer.html)`(``sg``, ``tg``, ``function``(``s``, ``t``)`` ``A0``[``k``]`` ``+`` ``B0``[``k``]``*``s`` ``+`` ``(``C0``[``k``]`` ``+`` ``D0``[``k``]``*``s``)``*``t`` ``-`` ``rhs``[``k``]``)`\
`    `[`contour`](https://rdrr.io/r/graphics/contour.html)`(``sg``, ``tg``, ``zz``, levels ``=`` ``0``, add ``=`` ``TRUE``, col ``=`` ``"#8E44AD"``, lwd ``=`` ``1.4``, lty ``=`` ``4``, drawlabels ``=`` ``FALSE``)`\
`  ``}`\
\
`  ``res`` ``<-`` `[`uc_exact_st_check`](https://sachsmc.github.io/uc-dag/r/reference/uc_exact_st_check.md)`(``p``, ``a0``, ``a1``, ``b0``, ``b1``)`\
`  ``if`` ``(``res``$``ok``)`` ``{`\
`    `[`points`](https://rdrr.io/r/graphics/points.html)`(``res``$``s``, ``res``$``t``, pch ``=`` ``19``, col ``=`` ``"#145A32"``, cex ``=`` ``1.3``)`\
`    `[`text`](https://rdrr.io/r/graphics/text.html)`(``res``$``s``, ``res``$``t``, `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``" (s*=%.2f, t*=%.2f)"``, ``res``$``s``, ``res``$``t``)``, pos ``=`` ``4``, cex ``=`` ``0.78``, col ``=`` ``"#145A32"``, font ``=`` ``2``)`\
`  ``}`\
`}`\
\
`op`` ``<-`` `[`par`](https://rdrr.io/r/graphics/par.html)`(``mfrow ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``1``, ``2``)``, mar ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``4.3``, ``4.3``, ``3.2``, ``1.0``)``, bg ``=`` ``"white"``)`\
`p_ok``   ``<-`` `[`uc_dist`](https://sachsmc.github.io/uc-dag/r/reference/uc_dist.md)`(``0.02``, ``0``, ``0.04``, ``0.025``, ``0.04``, ``0.60``, ``0.275``, ``0``)`\
`p_k159`` ``<-`` `[`uc_dist`](https://sachsmc.github.io/uc-dag/r/reference/uc_dist.md)`(``1``/``50``, ``0``, ``0``, ``1``/``40``, ``0``, ``3``/``5``, ``71``/``200``, ``0``)`\
\
`plot_st_slice``(``p_ok``, ``0.15``, ``0.20``, ``0.15``, ``0.80``,`\
`              ``"UC-Realizable p_ok at (0.15, 0.20, 0.15, 0.80)"``,`\
`              s_lim ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``-``0.04``, ``0.18``)``, t_lim ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``-``0.04``, ``0.24``)``)`\
[`legend`](https://rdrr.io/r/graphics/legend.html)`(``"topright"``,`\
`       legend ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``"Feasible (s,t) polygon"``, ``"Orbit 24 feasible"``, ``"O7 s-cut"``, ``"O7 t-cut"``, ``"O24 / O14"``)``,`\
`       fill ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``"#52BE80"``, ``"#EAEDED"``, ``NA``, ``NA``, ``NA``)``,`\
`       border ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``"#145A32"``, ``"#999999"``, ``NA``, ``NA``, ``NA``)``,`\
`       col ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``NA``, ``NA``, ``"#C0392B"``, ``"#D35400"``, ``"#2980B9"``)``,`\
`       lty ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``NA``, ``NA``, ``1``, ``1``, ``3``)``, lwd ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``NA``, ``NA``, ``2``, ``2``, ``1.8``)``, bty ``=`` ``"n"``, cex ``=`` ``0.72``)`\
\
`plot_st_slice``(``p_k159``, ``0.25``, ``0.25``, ``0.20``, ``0.80``,`\
`              ``"Non-UC pK159 at (0.25, 0.25, 0.20, 0.80)"``,`\
`              s_lim ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``-``0.08``, ``0.28``)``, t_lim ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``-``0.04``, ``0.30``)``)`\
[`points`](https://rdrr.io/r/graphics/points.html)`(``0.20``, ``0.00``, pch ``=`` ``1``, col ``=`` ``"#2980B9"``, cex ``=`` ``1.4``, lwd ``=`` ``2``)`\
[`text`](https://rdrr.io/r/graphics/text.html)`(``0.20``, ``0.015``, ``"Passes O24\n(violates O7)"``, pos ``=`` ``2``, cex ``=`` ``0.75``, col ``=`` ``"#2980B9"``, font ``=`` ``2``)`

![Feasible coupling region in (s, t) with active cut boundaries colored
and labeled by symmetry
orbit.](characterization_files/figure-html/fig-st-polytope-1.png)

Feasible coupling region in (s, t) with active cut boundaries colored
and labeled by symmetry orbit.

\
[`par`](https://rdrr.io/r/graphics/par.html)`(``op``)`

### 4.3 `uc_k159_poly` Hyperbola Beyond Evans 4.2 and Orbit 24

Fix $`p_{000} = 0.02`$, $`p_{110} = 0.025`$, $`p_{101} = 0.60`$ and vary
$`(u, v) = (p_{010}, p_{001})`$, with $`p_{011} = 0.355 - u - v`$. The
Lean-proved polynomial inequality `uc_k159_poly` (no square roots) then
reduces to the hyperbola
``` math
(0.02 + u)(0.02 + v) \ge 0.02 \times 0.025 = 0.0005
```
inside its regime ($`u, v < 0.0175`$). `pK159` at $`(0, 0)`$ lies below
the hyperbola, although it passes Evans 4.2 and Orbit 24. `p_ok` at
$`(0.04, 0.04)`$ is UC.

![Sampled tables around pK159. Colours distinguish floating-point
screening outcomes and witnesses. The archived full refutations on this
grid were separately checked in rational
arithmetic.](characterization_files/figure-html/fig-k159-slice-1.png)

Sampled tables around pK159. Colours distinguish floating-point
screening outcomes and witnesses. The archived full refutations on this
grid were separately checked in rational arithmetic.

Of the 222 sampled tables passing the fast screens, 24 were refuted by
the full search, 0 remained unknown, and 198 had witnesses within
tolerance. The separate exact pass verified 27 refutations on this grid,
including 24 of the full-search refutations. In an earlier version, a
later check found witnesses for 43 of the 67 points shaded “fails full”.
The archived 22-restart heuristic missed 45 of the witnesses found by
the full search.

### 4.4 The Sparse Benchmark: Gaps Between Evans 4.2 and UC

To test which orbit families and closed-form inequalities separate Evans
Theorem 4.2 from the UC model, we use a reproducible benchmark of sparse
distributions.

1.  **Sampling design.** We drew 1,000 probability tables from
    `Dirichlet(0.12)` (`set.seed(999)`) to sample near the faces and
    edges of $`\Delta_7`$.
2.  **Benchmark denominator.** Of the 1,000 random draws, 643 passed the
    Evans screen. Of those, 30 were refuted by the full membership
    pipeline. The hand-built `anti_40_50` and `p_diag` add two gaps,
    giving **32 cases** for the constraint-family comparisons. The
    counts are conditional on this selection and the sparse Dirichlet
    design.
3.  **History.** The first version of this benchmark screened candidates
    with a multi-start alternating LP (residual $`> 10^{-4}`$). It
    flagged 28 candidates, of which 26 are gaps (`g335` and `g483` are
    UC), and it missed six gaps (`g14, g74, g710, g754, g838, g848`).
    These have cells of mass $`10^{-20}`$ to $`10^{-8}`$, and their
    certified distance to the UC model is tiny (table below). `g74` is
    the most delicate: its distance lies between the witness tolerance
    ($`10^{-10}`$) and the default pruning threshold ($`10^{-7}`$). The
    floating-point search therefore returns `unknown`, and
    [`uc_membership_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_membership_check.md)
    escalates to exact rational arithmetic, which certifies a distance
    of at least 2.88e-10. (The floating-point independent check in
    `review/independent/` had first classified `g74` as UC, on the
    strength of a slightly negative LP residual.)
4.  **Validation sets.** Section 5.3 gives the archived counts of
    rejections, unknown results, and witnesses separately for five sets
    with different selection rules.

\
`fmt_lb`` ``<-`` ``function``(``x``)`` ``{`\
`  `[`vapply`](https://rdrr.io/r/base/lapply.html)`(``x``, ``function``(``v``)`` ``{`\
`    ``if`` ``(`[`is.na`](https://rdrr.io/r/base/NA.html)`(``v``)``)`` `[`return`](https://rdrr.io/r/base/function.html)`(``"—"``)`\
`    ``s`` ``<-`` ``10``^``(``2`` ``-`` `[`floor`](https://rdrr.io/r/base/Round.html)`(`[`log10`](https://rdrr.io/r/base/Log.html)`(``v``)``)``)`\
`    `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"%.2e"``, `[`floor`](https://rdrr.io/r/base/Round.html)`(``v`` ``*`` ``s``)`` ``/`` ``s``)`\
`  ``}``, `[`character`](https://rdrr.io/r/base/character.html)`(``1``)``)`\
`}`\
`gaps_tab`` ``<-`` `[`head`](https://rdrr.io/r/utils/head.html)`(``gaps``[`[`order`](https://rdrr.io/r/base/order.html)`(``gaps``$``distance_lb``)``, `[`c`](https://rdrr.io/r/base/c.html)`(``"name"``, ``"certificate"``, ``"distance_lb"``, ``"nodes"``)``]``, ``8``)`\
`gaps_tab``$``distance_lb`` ``<-`` ``fmt_lb``(``gaps_tab``$``distance_lb``)`\
`gaps_tab``$``certificate`` ``<-`` `[`ifelse`](https://rdrr.io/r/base/ifelse.html)`(``gaps_tab``$``certificate`` ``==`` ``"bnb_exact"``, ``"Rationally verified"``,`\
`                               ``"Floating-point refutation"``)`\
[`names`](https://rdrr.io/r/base/names.html)`(``gaps_tab``)`` ``<-`` `[`c`](https://rdrr.io/r/base/c.html)`(``"Case"``, ``"Refutation in original run"``, ``"L1 lower bound"``, ``"Nodes"``)`\
`knitr``::`[`kable`](https://rdrr.io/pkg/knitr/man/kable.html)`(``gaps_tab``, row.names ``=`` ``FALSE``, align ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``"l"``, ``"l"``, ``"r"``, ``"r"``)``,`\
`             caption ``=`` ``"Eight gap cases with the smallest reported L1 lower bounds. The table shows the original run, with bounds rounded downward for display. The separate exact rerun verified their refutations."``)`

| Case | Refutation in original run | L1 lower bound | Nodes |
|:-----|:---------------------------|---------------:|------:|
| g74  | Rationally verified        |       2.88e-10 |   198 |
| g754 | Floating-point refutation  |       1.01e-07 |   777 |
| g714 | Floating-point refutation  |       1.19e-07 |   481 |
| g14  | Floating-point refutation  |       3.28e-07 |   100 |
| g710 | Floating-point refutation  |       3.65e-07 |   738 |
| g741 | Floating-point refutation  |       1.21e-06 |  4004 |
| g848 | Floating-point refutation  |       4.74e-06 |    58 |
| g838 | Floating-point refutation  |       5.35e-05 |    83 |

Eight gap cases with the smallest reported L1 lower bounds. The table
shows the original run, with bounds rounded downward for display. The
separate exact rerun verified their refutations. {.table}

The exact rerun considered all benchmark gaps and the refuted slice
points of §4.1 and §4.3 whose original refutation came from a method
other than the Evans screen. Rational pruning verified 61 of 61
refutations in total.

The figure shows seven representative tables, including `g335`, for
which the pipeline found a witness after the original heuristic had
missed it. The columns include individual checks, cut-subset searches,
and the full membership pipeline used as the reference classification.

\
`P_mat`` ``<-`` ``bench``$``anatomy``$``P`\
`cell_names`` ``<-`` `[`c`](https://rdrr.io/r/base/c.html)`(``"000"``, ``"100"``, ``"010"``, ``"110"``, ``"001"``, ``"101"``, ``"011"``, ``"111"``)`\
[`colnames`](https://rdrr.io/r/base/colnames.html)`(``P_mat``)`` ``<-`` ``cell_names`\
`status_mat`` ``<-`` ``bench``$``anatomy``$``status`\
`test_names`` ``<-`` `[`c`](https://rdrr.io/r/base/c.html)`(``"Evans\n4.2"``, ``"uc_k159\npoly"``, ``"Decoupled\n104"``, ``"Relaxation\n126"``, ``"Full UC\npipeline"``)`\
`ok_mat`` ``<-`` `[`matrix`](https://rdrr.io/r/base/matrix.html)`(`[`match`](https://rdrr.io/r/base/match.html)`(``status_mat``, `[`c`](https://rdrr.io/r/base/c.html)`(``"fails"``, ``"non_member"``, ``"unknown"``, ``"passes"``, ``"member"``)``)``, `[`nrow`](https://rdrr.io/r/base/nrow.html)`(``status_mat``)``)`\
`S_num`` ``<-`` `[`ifelse`](https://rdrr.io/r/base/ifelse.html)`(``ok_mat`` ``<=`` ``2``, ``0L``, `[`ifelse`](https://rdrr.io/r/base/ifelse.html)`(``ok_mat`` ``==`` ``3``, ``1L``, ``2L``)``)`\
`L_txt`` ``<-`` `[`matrix`](https://rdrr.io/r/base/matrix.html)`(`[`c`](https://rdrr.io/r/base/c.html)`(``fails ``=`` ``"Refuted"``, non_member ``=`` ``"Refuted"``, unknown ``=`` ``"Unknown"``, passes ``=`` ``"Pass"``, member ``=`` ``"Witness"``)``[``status_mat``]``,`\
`                `[`nrow`](https://rdrr.io/r/base/nrow.html)`(``status_mat``)``)`\
\
`op`` ``<-`` `[`par`](https://rdrr.io/r/graphics/par.html)`(``mfrow ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``1``, ``2``)``, bg ``=`` ``"white"``)`\
[`par`](https://rdrr.io/r/graphics/par.html)`(``mar ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``4.3``, ``6.2``, ``3.2``, ``1.5``)``)`\
`P_plot`` ``<-`` `[`t`](https://rdrr.io/r/base/t.html)`(``P_mat``[`[`nrow`](https://rdrr.io/r/base/nrow.html)`(``P_mat``)``:``1``, ``]``)`\
`pal_p`` ``<-`` `[`colorRampPalette`](https://rdrr.io/r/grDevices/colorRamp.html)`(`[`c`](https://rdrr.io/r/base/c.html)`(``"#F8F9F9"``, ``"#AED6F1"``, ``"#2E86C1"``, ``"#1B4F72"``)``)``(``50``)`\
[`image`](https://rdrr.io/r/graphics/image.html)`(``1``:``8``, ``1``:`[`nrow`](https://rdrr.io/r/base/nrow.html)`(``P_mat``)``, ``P_plot``, col ``=`` ``pal_p``, zlim ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``0``, `[`max`](https://rdrr.io/r/base/Extremes.html)`(``P_plot``)``)``,`\
`      axes ``=`` ``FALSE``, xlab ``=`` ``"Cell (x, y, z)"``, ylab ``=`` ``""``,`\
`      main ``=`` ``"Cell Mass Profiles of Benchmark Examples"``)`\
[`axis`](https://rdrr.io/r/graphics/axis.html)`(``1``, at ``=`` ``1``:``8``, labels ``=`` ``cell_names``, cex.axis ``=`` ``0.85``)`\
[`axis`](https://rdrr.io/r/graphics/axis.html)`(``2``, at ``=`` ``1``:`[`nrow`](https://rdrr.io/r/base/nrow.html)`(``P_mat``)``, labels ``=`` `[`rev`](https://rdrr.io/r/base/rev.html)`(`[`rownames`](https://rdrr.io/r/base/colnames.html)`(``P_mat``)``)``, las ``=`` ``1``, cex.axis ``=`` ``0.85``)`\
`for`` ``(``r`` ``in`` ``1``:`[`nrow`](https://rdrr.io/r/base/nrow.html)`(``P_mat``)``)`` ``for`` ``(``c`` ``in`` ``1``:``8``)`` ``{`\
`  ``val`` ``<-`` ``P_plot``[``c``, ``r``]`\
`  ``if`` ``(``val`` ``>=`` ``0.01``)`` `[`text`](https://rdrr.io/r/graphics/text.html)`(``c``, ``r``, `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"%.2f"``, ``val``)``, cex ``=`` ``0.72``, col ``=`` `[`ifelse`](https://rdrr.io/r/base/ifelse.html)`(``val`` ``>`` ``0.35``, ``"white"``, ``"#1C2833"``)``, font ``=`` ``2``)`\
`}`\
[`box`](https://rdrr.io/r/graphics/box.html)`(``)`\
\
[`par`](https://rdrr.io/r/graphics/par.html)`(``mar ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``4.3``, ``5.5``, ``3.2``, ``1.2``)``)`\
`S_plot`` ``<-`` `[`t`](https://rdrr.io/r/base/t.html)`(``S_num``[`[`nrow`](https://rdrr.io/r/base/nrow.html)`(``S_num``)``:``1``, ``]``)`\
`L_plot`` ``<-`` `[`t`](https://rdrr.io/r/base/t.html)`(``L_txt``[`[`nrow`](https://rdrr.io/r/base/nrow.html)`(``L_txt``)``:``1``, ``]``)`\
[`image`](https://rdrr.io/r/graphics/image.html)`(``1``:`[`ncol`](https://rdrr.io/r/base/nrow.html)`(``S_num``)``, ``1``:`[`nrow`](https://rdrr.io/r/base/nrow.html)`(``S_num``)``, ``S_plot``,`\
`      col ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``"#F5B7B1"``, ``"#FAD7A0"``, ``"#ABEBC6"``)``, breaks ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``-``0.5``, ``0.5``, ``1.5``, ``2.5``)``,`\
`      axes ``=`` ``FALSE``, xlab ``=`` ``"Constraint Family"``, ylab ``=`` ``""``,`\
`      main ``=`` ``"Archived Check Results"``)`\
[`axis`](https://rdrr.io/r/graphics/axis.html)`(``1``, at ``=`` ``1``:`[`ncol`](https://rdrr.io/r/base/nrow.html)`(``S_num``)``, labels ``=`` ``test_names``, cex.axis ``=`` ``0.76``, padj ``=`` ``0.4``, tick ``=`` ``FALSE``)`\
[`axis`](https://rdrr.io/r/graphics/axis.html)`(``2``, at ``=`` ``1``:`[`nrow`](https://rdrr.io/r/base/nrow.html)`(``S_num``)``, labels ``=`` `[`rev`](https://rdrr.io/r/base/rev.html)`(`[`rownames`](https://rdrr.io/r/base/colnames.html)`(``status_mat``)``)``, las ``=`` ``1``, cex.axis ``=`` ``0.85``)`\
[`abline`](https://rdrr.io/r/graphics/abline.html)`(``h ``=`` `[`seq`](https://rdrr.io/r/base/seq.html)`(``0.5``, `[`nrow`](https://rdrr.io/r/base/nrow.html)`(``S_num``)`` ``+`` ``0.5``, by ``=`` ``1``)``, col ``=`` ``"white"``, lwd ``=`` ``2``)`\
[`abline`](https://rdrr.io/r/graphics/abline.html)`(``v ``=`` `[`seq`](https://rdrr.io/r/base/seq.html)`(``0.5``, `[`ncol`](https://rdrr.io/r/base/nrow.html)`(``S_num``)`` ``+`` ``0.5``, by ``=`` ``1``)``, col ``=`` ``"white"``, lwd ``=`` ``2``)`\
`for`` ``(``r`` ``in`` ``1``:`[`nrow`](https://rdrr.io/r/base/nrow.html)`(``S_num``)``)`` ``for`` ``(``c`` ``in`` ``1``:`[`ncol`](https://rdrr.io/r/base/nrow.html)`(``S_num``)``)`` ``{`\
`  `[`text`](https://rdrr.io/r/graphics/text.html)`(``c``, ``r``, ``L_plot``[``c``, ``r``]``, cex ``=`` ``0.74``, font ``=`` ``2``, col ``=`` `[`ifelse`](https://rdrr.io/r/base/ifelse.html)`(``S_plot``[``c``, ``r``]`` ``==`` ``2L``, ``"#145A32"``, ``"#78281F"``)``)`\
`}`\
[`box`](https://rdrr.io/r/graphics/box.html)`(``)`

![Cell probabilities and archived outcomes for seven benchmark tables.
The last column uses the full membership pipeline, including the fast
checks.](characterization_files/figure-html/fig-gap-anatomy-1.png)

Cell probabilities and archived outcomes for seven benchmark tables. The
last column uses the full membership pipeline, including the fast
checks.

\
[`par`](https://rdrr.io/r/graphics/par.html)`(``op``)`

### 4.5 Latent Dimension Reduction and Gap Detection by Orbit Family

The direct factorization has 22 free latent real parameters, with 3 each
for $`\alpha,\beta`$ and 16 for $`q`$. The cuts eliminate $`q`$,
Fourier–Motzkin eliminates $`t`$, and the fixed-marginal calculation
handles $`s`$. This leaves four interventional marginals for the witness
search. The global search uses the six free coordinates of the two
response-type simplices and relaxes their product by linear constraints.
These counts describe the formulations. A runtime comparison requires
matched inputs, tolerances, and budgets. The closed-form inequalities
use zero latent variables and give necessary conditions.

![Formulation dimensions and archived gap counts. The full pipeline is
the reference classification on this selected set and can use the fast
checks.](characterization_files/figure-html/fig-cad-and-coverage-1.png)

Formulation dimensions and archived gap counts. The full pipeline is the
reference classification on this selected set and can use the fast
checks.

## 5. Worked Examples Using `ucbinary`

### 5.1 Checking Distributions and Recovering Witnesses

\
`# 1. UC-realizable anti-diagonal distribution: p010 * p001 = 0.45 * 0.05 = p110 * p101 = 0.05 * 0.45`\
`p_4545`` ``<-`` `[`uc_dist`](https://sachsmc.github.io/uc-dag/r/reference/uc_dist.md)`(``0``, ``0``, ``0.45``, ``0.05``, ``0.05``, ``0.45``, ``0``, ``0``)`\
`res_4545`` ``<-`` `[`uc_membership_check`](https://sachsmc.github.io/uc-dag/r/reference/uc_membership_check.md)`(``p_4545``)`\
[`cat`](https://rdrr.io/r/base/cat.html)`(``"anti_45_45:"``, ``res_4545``$``status``, ``"| witness LP realization error:"``,`\
`    `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"%.2e"``, ``res_4545``$``verification``$``lp_l_inf_error``)``, ``"\n"``)`

    ## anti_45_45: member | witness LP realization error: 3.33e-16

\
[`print`](https://rdrr.io/r/base/print.html)`(`[`round`](https://rdrr.io/r/base/Round.html)`(``res_4545``$``alpha``, ``4``)``)`

    ## [1] 0.5 0.0 0.0 0.5

\
[`print`](https://rdrr.io/r/base/print.html)`(`[`round`](https://rdrr.io/r/base/Round.html)`(``res_4545``$``beta``, ``4``)``)`

    ## [1] 0.0 0.9 0.1 0.0

\
`# 2. Refuted by the anti-diagonal cross-ratio law (passes Evans 4.2!)`\
`p_4050`` ``<-`` `[`uc_dist`](https://sachsmc.github.io/uc-dag/r/reference/uc_dist.md)`(``0``, ``0``, ``0.40``, ``0.05``, ``0.05``, ``0.50``, ``0``, ``0``)`\
`r_4050`` ``<-`` `[`uc_membership_check`](https://sachsmc.github.io/uc-dag/r/reference/uc_membership_check.md)`(``p_4050``)`\
[`cat`](https://rdrr.io/r/base/cat.html)`(``"\nanti_40_50 Evans 4.2 ok:"``, `[`uc_evans_bounds`](https://sachsmc.github.io/uc-dag/r/reference/uc_evans_bounds.md)`(``p_4050``)``$``ok``, ``"| status:"``, ``r_4050``$``status``,`\
`    ``"| certificate:"``, ``r_4050``$``certificate``, ``"\n"``)`

    ## 
    ## anti_40_50 Evans 4.2 ok: TRUE | status: non_member | certificate: cross_ratio

\
`# 3. Lean witness pK159: passes Evans 4.2 AND Orbit 24, refuted by uc_k159_poly`\
`p_k159`` ``<-`` `[`uc_dist`](https://sachsmc.github.io/uc-dag/r/reference/uc_dist.md)`(``1``/``50``, ``0``, ``0``, ``1``/``40``, ``0``, ``3``/``5``, ``71``/``200``, ``0``)`\
`res_k159`` ``<-`` `[`uc_membership_check`](https://sachsmc.github.io/uc-dag/r/reference/uc_membership_check.md)`(``p_k159``)`\
[`cat`](https://rdrr.io/r/base/cat.html)`(``"\npK159 Evans 4.2 ok:"``, `[`uc_evans_bounds`](https://sachsmc.github.io/uc-dag/r/reference/uc_evans_bounds.md)`(``p_k159``)``$``ok``, ``"| status:"``, ``res_k159``$``status``,`\
`    ``"| certificate:"``, ``res_k159``$``certificate``, ``"\n"``)`

    ## 
    ## pK159 Evans 4.2 ok: TRUE | status: non_member | certificate: k159

\
`# 4. The same, certified by branch-and-bound alone in exact rational arithmetic`\
`r_exact`` ``<-`` `[`uc_certify`](https://sachsmc.github.io/uc-dag/r/reference/uc_certify.md)`(``gmp``::`[`as.bigq`](https://rdrr.io/pkg/gmp/man/bigrational.html)`(`[`c`](https://rdrr.io/r/base/c.html)`(``"1/50"``, ``"0"``, ``"0"``, ``"1/40"``, ``"0"``, ``"3/5"``, ``"71/200"``, ``"0"``)``)``, exact ``=`` ``TRUE``)`\
[`cat`](https://rdrr.io/r/base/cat.html)`(``"pK159 exact branch-and-bound:"``, ``r_exact``$``status``, ``"| certified L1 distance >="``,`\
`    `[`signif`](https://rdrr.io/r/base/Round.html)`(``r_exact``$``distance_lb``, ``3``)``, ``"\n"``)`

    ## pK159 exact branch-and-bound: non_member | certified L1 distance >= 0.00333

### 5.2 Orbit-Subset Relaxations vs. the Full Model

Counts below are conditional on the 32 selected gaps of §4.4. The table
counts only refutations as detections.

- `Orbit 1` (`8` cuts, Evans 4.2): 0 / 32 (zero by construction: every
  gap passes Evans 4.2).
- `uc_k159_poly` (closed form): 6 / 32.
- `Orbits 1 + 24`: 11 / 32; `Orbits 1 + 7`: 24 / 32.
- `9` decoupled orbits (`104` cuts): 25 / 32; adding Orbit 24 (`106`
  cuts): 26 / 32 (missed: g300, g710, g714, g741, g855, g976).
- `126`-cut relaxation (`106` + Orbits `{17, 14, 21}`): 29 / 32 (missed:
  g300, g710, g976). It is not closed under the order-64
  variable-relabeling group (§2.1).
- Full membership pipeline (reference): 32 / 32 by construction. The
  pipeline can use fast checks and the transport formulation. An all-cut
  search uses a different residual from the transport search, which
  matters for cases close to the model such as `g74`.

Exact feasibility is monotone over nested cut sets. Budget-limited
searches and different residual tolerances can affect the reported
outcomes. 1 verdict is unknown within the search budget (g74 under
Orbits 1 + 24). The following example compares the 126-cut witness for
`g300` with the full-model result.

\
[`set.seed`](https://rdrr.io/r/base/Random.html)`(``999``)`\
`draws`` ``<-`` `[`lapply`](https://rdrr.io/r/base/lapply.html)`(``1``:``1000``, ``function``(``k``)`` ``{`` ``p`` ``<-`` `[`rgamma`](https://rdrr.io/r/stats/GammaDist.html)`(``8``, ``0.12``)``; ``p`` ``/`` `[`sum`](https://rdrr.io/r/base/sum.html)`(``p``)`` ``}``)`\
`g300`` ``<-`` ``draws``[[``300``]``]`\
`r_rel`` ``<-`` `[`uc_membership_check`](https://sachsmc.github.io/uc-dag/r/reference/uc_membership_check.md)`(``g300``, mode ``=`` ``"relaxation_126"``)`\
`r_full`` ``<-`` `[`uc_membership_check`](https://sachsmc.github.io/uc-dag/r/reference/uc_membership_check.md)`(``g300``)`\
[`cat`](https://rdrr.io/r/base/cat.html)`(``"g300 relaxation_126:"``, ``r_rel``$``status``,`\
`    ``"| transport LP error of its witness ="``, `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"%.6f"``, ``r_rel``$``verification``$``lp_l_inf_error``)``, ``"\n"``)`

    ## g300 relaxation_126: passes | transport LP error of its witness = 0.001198

\
[`cat`](https://rdrr.io/r/base/cat.html)`(``"g300 UC model      :"``, ``r_full``$``status``, ``"| certificate:"``, ``r_full``$``certificate``,`\
`    ``"| L1 distance to UC >="``, `[`signif`](https://rdrr.io/r/base/Round.html)`(``r_full``$``distance_lb``, ``3``)``, ``"\n"``)`

    ## g300 UC model      : non_member | certificate: bnb | L1 distance to UC >= 0.000193

### 5.3 Observed False Rejections and Unresolved Cases

S1–S3 are generated from UC parameters. S1 has 200 draws from
[`uc_sample_true()`](https://sachsmc.github.io/uc-dag/r/reference/uc_sample_true.md),
S2 has 300 draws with deterministic treatment kernels, and S3 has 100
draws with zero type probabilities. S4 has 26 tables selected by
numerical searches along rays from historical gap cases towards the
uniform law. S5 consists of grid points the same membership pipeline
classified as `member`. The latter two sets are diagnostics for the
search. S5 is selected on the outcome being reported.

The table gives the observed `non_member`, `unknown`, and
tolerance-witness counts separately. The heuristic-miss columns count
all outcomes without a witness at the specified restart budget. Each
count applies to its stated set and run.

\
`sp`` ``<-`` ``bench``$``specificity`\
[`names`](https://rdrr.io/r/base/names.html)`(``sp``)`` ``<-`` `[`c`](https://rdrr.io/r/base/c.html)`(``"Set"``, ``"Tables"``, ``"Reported non_member"``, ``"Unknown"``, ``"Witness within tolerance"``,`\
`               ``"heuristic miss (6)"``, ``"heuristic miss (25)"``, ``"heuristic miss (200)"``)`\
`knitr``::`[`kable`](https://rdrr.io/pkg/knitr/man/kable.html)`(``sp``, row.names ``=`` ``FALSE``)`

| Set | Tables | Reported non_member | Unknown | Witness within tolerance | heuristic miss (6) | heuristic miss (25) | heuristic miss (200) |
|:---|---:|---:|---:|---:|---:|---:|---:|
| S1 | 200 | 0 | 0 | 200 | 0 | 0 | NA |
| S2 | 300 | 0 | 0 | 300 | 6 | 0 | NA |
| S3 | 100 | 0 | 0 | 100 | 6 | 5 | NA |
| S4 | 26 | 0 | 0 | 26 | 19 | 19 | 18 |
| S5 | 291 | 0 | 0 | 291 | 184 | 52 | NA |

A separate live check uses 30 generatively constructed tables.

\
`true_draws`` ``<-`` `[`uc_sample_true`](https://sachsmc.github.io/uc-dag/r/reference/uc_sample_true.md)`(``30L``, alpha_shape ``=`` ``0.2``, seed ``=`` ``321``)`\
`st`` ``<-`` `[`vapply`](https://rdrr.io/r/base/lapply.html)`(``true_draws``, ``function``(``d``)`` `[`uc_membership_check`](https://sachsmc.github.io/uc-dag/r/reference/uc_membership_check.md)`(``d``$``p``)``$``status``, `[`character`](https://rdrr.io/r/base/character.html)`(``1``)``)`\
[`print`](https://rdrr.io/r/base/print.html)`(`[`table`](https://rdrr.io/r/base/table.html)`(``st``)``)`

    ## st
    ## member 
    ##     30

## 6. Bounds on the Average Treatment Effect (ATE)

The Average Treatment Effect (ATE) of $`X`$ on $`Y`$ is
``` math
\text{ATE} := P(Y(X = 1) = 1) - P(Y(X = 0) = 1).
```
In the interventional–coupling parameterization
$`\beta = \text{betaOf}(b_0, b_1, t)`$ (where $`b_0 = P(Y(0) = 0)`$ and
$`b_1 = P(Y(1) = 0)`$), this is (`BinaryCubeATE.lean`: `ateOf_betaOf`)
``` math
\text{ATE} = (1 - b_1) - (1 - b_0) = b_0 - b_1.
```

### 6.1 Characterization of the UC ATE Set

- **Evans Theorem 4.2 ATE bounds (`uc_evans_ate_bounds`).** Ignoring
  cross-$`X`$ constraints gives independent intervals
  $`b_0 \in [b_{0,\text{lo}}, b_{0,\text{hi}}]`$ and
  $`b_1 \in [b_{1,\text{lo}}, b_{1,\text{hi}}]`$, hence the closed-form
  outer interval
  $`[b_{0,\text{lo}} - b_{1,\text{hi}},\; b_{0,\text{hi}} - b_{1,\text{lo}}]`$.
- **UC ATE characterization (Lean:
  `inUCModelATE_iff_4d_t_eliminated`).** A value $`\delta`$ is the ATE
  of *some* measurable UC-SCM realizing $`p`$ if and only if
  $`(a_0, a_1, b_0, s)`$ satisfies the division-free Fourier–Motzkin
  cuts with $`b_1 = b_0 - \delta`$.
- **Computation (R).**
  - [`uc_ate_bracket()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_bracket.md)
    reports an approximate witness ATE in `inner_approx` and a
    floating-point relaxation estimate in `outer`. With `exact = TRUE`,
    `inner_rational` is an attained value if a rational witness was
    recovered. `outer_rational` records the separately verified
    one-sided bound, also displayed as `outer_exact`. Exact-mode
    completion requires both guarantees and the requested bracket width.
  - `uc_ate_feasible(p, delta)` checks a single value. Its default
    positive result is a tolerance witness. Exact mode requires rational
    attainment and can return `unknown`.
  - `uc_ate_gap_certify(p, lo, hi)` checks an interval. An exact-mode
    `gap` proves exclusion for the rational law.
  - [`uc_ate_bounds()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_bounds.md)
    uses a grid to propose gaps. It reports `disconnected = TRUE` only
    for a rationally verified gap strictly between two rational
    witnesses for the same law. A missed gap leaves connectedness
    unresolved.
- **Disconnected identification and strict tightness.** Lean proves the
  two-point set $`\{-0.80,0\}`$ for the rational law `anti_45_45`
  (`p4545_ate_iff`). Evans 4.2 allows the whole interval $`[-0.80,0]`$.
  Draw 3 below illustrates narrower numerical extrema on a different
  law.

\
`b45`` ``<-`` ``bench``$``ate``$``bounds``$``anti_45_45`\
[`cat`](https://rdrr.io/r/base/cat.html)`(``"anti_45_45 Evans ATE :"``, `[`round`](https://rdrr.io/r/base/Round.html)`(``b45``$``evans_bounds``, ``3``)``, ``"\n"``)`

    ## anti_45_45 Evans ATE : -0.8 0

\
[`cat`](https://rdrr.io/r/base/cat.html)`(``"anti_45_45 exact set (Lean): {-0.8, 0}\n"``)`

    ## anti_45_45 exact set (Lean): {-0.8, 0}

\
[`cat`](https://rdrr.io/r/base/cat.html)`(``"anti_45_45 numerical witness ATEs:"``, `[`round`](https://rdrr.io/r/base/Round.html)`(``b45``$``inner``, ``4``)``, ``"\n"``)`

    ## anti_45_45 numerical witness ATEs: -0.8 0

\
`b3`` ``<-`` ``bench``$``ate``$``bounds``[[``"UC draw 3"``]``]`\
[`cat`](https://rdrr.io/r/base/cat.html)`(`[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"\nUC draw 3 (generator ATE = %.3f)\n  Evans bounds [%.4f, %.4f]\n  Witness ATEs %.4f and %.4f\n  Numerical outer bounds [%.4f, %.4f]\n"``,`\
`            ``b3``$``true_ate``, ``b3``$``evans_bounds``[``1``]``, ``b3``$``evans_bounds``[``2``]``, ``b3``$``inner``[``1``]``, ``b3``$``inner``[``2``]``, ``b3``$``outer``[``1``]``, ``b3``$``outer``[``2``]``)``)`

    ## 
    ## UC draw 3 (generator ATE = 0.667)
    ##   Evans bounds [-0.1684, 0.8316]
    ##   Witness ATEs -0.0801 and 0.8315
    ##   Numerical outer bounds [-0.0802, 0.8316]

### 6.2 Visualizing UC ATE Sets vs. Evans Theorem 4.2

![The plot shows individual witness ATEs as dots, enclosing bounds as
dashed lines, and the excluded gap of the exact two-point example as an
orange
interval.](characterization_files/figure-html/fig-ate-bounds-1.png)

Left, numerical feasibility checks at sampled ATE values for draw 3.
Right, separate markers for tolerance witnesses, enclosing bounds, and
the exact two-point set for anti_45_45.

**Full-support example.** In each of the two realizations of
`anti_45_45`, independently flip the outcome bits $`Y`$ and $`Z`$ with
probability $`\eta`$. Use the same flip for both potential responses of
a given outcome. Each flip can be absorbed into the corresponding latent
variable, preserving independence, and the treatment rule can continue
to use the original types. The observed law after the flips is common to
both realizations and has full support for $`0<\eta<1`$. The ATE values
become $`-0.8(1-2\eta)`$ and $`0`$.

The set of attainable $`(p,\mathrm{ATE})`$ pairs is compact. It is the
continuous image of a product of the two finite simplices and the
treatment-kernel cube. Therefore a closed interval strictly inside
$`(-0.8,0)`$ remains excluded for observed laws sufficiently close to
`anti_45_45`. At $`\eta=1/10{,}000`$, the following exact calculation
verifies exclusion of $`[-3/5,-1/5]`$. The two constructed effects lie
on opposite sides, so this full-support law has a disconnected
identified set.

\
`q`` ``<-`` ``gmp``::`[`as.bigq`](https://rdrr.io/pkg/gmp/man/bigrational.html)\
`p_full`` ``<-`` `[`q`](https://rdrr.io/r/base/quit.html)`(`[`c`](https://rdrr.io/r/base/c.html)`(``9999``, ``9999``, ``89982001``, ``9998001``, ``9998001``, ``89982001``, ``9999``, ``9999``)``)`` ``/`` ``200000000`\
`g`` ``<-`` `[`uc_ate_gap_certify`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_gap_certify.md)`(``p_full``, `[`q`](https://rdrr.io/r/base/quit.html)`(``"-3/5"``)``, `[`q`](https://rdrr.io/r/base/quit.html)`(``"-1/5"``)``, exact ``=`` ``TRUE``,`\
`                       max_nodes ``=`` ``500L``, return_proof ``=`` ``TRUE``)`\
[`c`](https://rdrr.io/r/base/c.html)`(``status ``=`` ``g``$``status``, evidence ``=`` ``g``$``evidence``,`\
`  replayed ``=`` `[`uc_check_proof`](https://sachsmc.github.io/uc-dag/r/reference/uc_check_proof.md)`(``g``$``certify``$``proof``)``$``valid``)`

    ##                status              evidence              replayed 
    ##                 "gap" "rational_refutation"                "TRUE"

### 6.3 Relation to the Manski and Balke–Pearl Bounds

The binary UC model sits strictly between two classical causal models on
the same variables $`(X, Y, Z)`$ (formalized end-to-end in Lean 4 in
`UCConstraints/ManskiIVComparison.lean`):

- **Merged (Manski) model:** merges $`(U_1, U_2)`$ into a single
  unrestricted latent $`U \to \{X, Y, Z\}`$. It imposes no constraints
  on $`p`$ (`inMergedModel_iff_mem_stdSimplex`), and its sharp ATE
  identified set is Manski’s (1990) no-assumption interval
  ([`uc_manski_ate_bounds()`](https://sachsmc.github.io/uc-dag/r/reference/uc_manski_ate_bounds.md),
  Lean: `inMergedModelATE_iff_manskiBounds`).
- **Binary IV (Balke–Pearl) model:** removes the edge $`X \to Z`$ from
  UC, so $`Z`$ is determined by $`U_1`$ alone and
  $`Z \perp\!\!\!\perp (Y(0), Y(1))`$. Its observable constraints are
  Pearl’s (1995) instrumental inequalities
  ([`uc_pearl_iv_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_pearl_iv_check.md),
  Lean: `inIVModel_implies_pearlIV`, complete in the binary case by
  Bonet 2001), and its sharp ATE bounds are the 16-term
  Balke–Pearl (1997) bounds
  ([`uc_balke_pearl_bounds()`](https://sachsmc.github.io/uc-dag/r/reference/uc_balke_pearl_bounds.md),
  Lean: `inIVModelATE_implies_balkePearl`).

Because removing $`X \to Z`$ restricts UC and merging $`(U_1, U_2)`$
relaxes it,
``` math
\mathcal{M}_{\mathrm{IV}} \subsetneq \mathcal{M}_{\mathrm{UC}} \subsetneq \Delta_7, \qquad [\mathrm{BP}(p)] \subseteq [\mathrm{UC}(p)] \subseteq [\mathrm{Manski}(p)] \quad \text{for every } p \in \mathcal{M}_{\mathrm{IV}}.
```
Strictness of both marginal inclusions is witnessed by
$`p_2 = (1,1,1,0,0,0,0,1)/4 \in \mathcal{M}_{\mathrm{UC}} \setminus \mathcal{M}_{\mathrm{IV}}`$
(Pearl’s $`X = 1`$ inequality equals $`4/3 > 1`$; Lean:
`inUCModel_pUCNotIV`, `not_inIVModel_pUCNotIV`) and
$`p_3 = (1,0,0,0,0,0,1,0)/2 \in \Delta_7 \setminus \mathcal{M}_{\mathrm{UC}}`$
(`inMergedModel_pNotUC`, `not_inUCModel_pNotUC`).

Crucially, **Balke–Pearl bounds are not valid under UC, even when the
observed distribution is strictly interior to the IV model** (Lean:
`balkePearl_invalid_under_UC`). Consider the full-support distribution
$`p^*`$ generated by $`\alpha = (1/10, 0, 8/10, 1/10)`$ (so $`Z(x) = x`$
for $`80\%`$ of units), $`Y(0) = Y(1) \sim \mathrm{Bern}(1/2)`$ (true
ATE $`= 0`$), and $`P(X = 1 \mid Y \equiv 1) = 4/5`$,
$`P(X = 1 \mid Y \equiv 0) = 1/5`$:
``` math
100\,p^*(x,y,z): \quad 000{:}36,\; 100{:}1,\; 010{:}9,\; 110{:}4,\; 001{:}4,\; 101{:}9,\; 011{:}1,\; 111{:}36.
```
Both of Pearl’s instrumental inequalities equal $`9/10<1`$. The UC
realization above and the IV realizations in `pStar_inIVModelATE_iff`
generate the same observed law $`p^*`$. Their observable data are
therefore indistinguishable. Lean gives the sharp IV identified set
$`[11/25,16/25]=[0.44,0.64]`$, which excludes the effect $`0`$ of the
displayed UC realization. The exact UC identified set equals the Manski
interval $`[-1/5,4/5]=[-0.20,0.80]`$ (`pStar_inUCModelATE_iff`). The
second IV-compatible example below compares the numerical UC extrema
with the Balke–Pearl, Evans, and Manski bounds.

\
`p_star`` ``<-`` `[`uc_dist`](https://sachsmc.github.io/uc-dag/r/reference/uc_dist.md)`(``0.36``, ``0.01``, ``0.09``, ``0.04``, ``0.04``, ``0.09``, ``0.01``, ``0.36``)`\
`p_show`` ``<-`` `[`uc_dist`](https://sachsmc.github.io/uc-dag/r/reference/uc_dist.md)`(``0.125``, ``0``, ``0.125``, ``0.3``, ``0.125``, ``0.2``, ``0.125``, ``0``)`\
\
`show_lo`` ``<-`` `[`uc_ate_bracket`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_bracket.md)`(``p_show``, ``"lower"``, gap_tol ``=`` ``5e-3``, max_nodes ``=`` ``1500L``)`\
`show_hi`` ``<-`` `[`uc_ate_bracket`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_bracket.md)`(``p_show``, ``"upper"``, gap_tol ``=`` ``5e-3``, max_nodes ``=`` ``1500L``)`\
\
`tbl_iv`` ``<-`` `[`data.frame`](https://rdrr.io/r/base/data.frame.html)`(`\
`  Distribution ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``"showcase"``, ``"p* (true ATE = 0)"``)``,`\
`  Manski ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(`\
`    `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"[%.3f, %.3f]"``, `[`uc_manski_ate_bounds`](https://sachsmc.github.io/uc-dag/r/reference/uc_manski_ate_bounds.md)`(``p_show``)``$``ate_lo``, `[`uc_manski_ate_bounds`](https://sachsmc.github.io/uc-dag/r/reference/uc_manski_ate_bounds.md)`(``p_show``)``$``ate_hi``)``,`\
`    `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"[%.3f, %.3f]"``, `[`uc_manski_ate_bounds`](https://sachsmc.github.io/uc-dag/r/reference/uc_manski_ate_bounds.md)`(``p_star``)``$``ate_lo``, `[`uc_manski_ate_bounds`](https://sachsmc.github.io/uc-dag/r/reference/uc_manski_ate_bounds.md)`(``p_star``)``$``ate_hi``)`\
`  ``)``,`\
`  Evans ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(`\
`    `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"[%.3f, %.3f]"``, `[`uc_evans_ate_bounds`](https://sachsmc.github.io/uc-dag/r/reference/uc_evans_ate_bounds.md)`(``p_show``)``$``ate_lo``, `[`uc_evans_ate_bounds`](https://sachsmc.github.io/uc-dag/r/reference/uc_evans_ate_bounds.md)`(``p_show``)``$``ate_hi``)``,`\
`    `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"[%.3f, %.3f]"``, `[`uc_evans_ate_bounds`](https://sachsmc.github.io/uc-dag/r/reference/uc_evans_ate_bounds.md)`(``p_star``)``$``ate_lo``, `[`uc_evans_ate_bounds`](https://sachsmc.github.io/uc-dag/r/reference/uc_evans_ate_bounds.md)`(``p_star``)``$``ate_hi``)`\
`  ``)``,`\
`  UC ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(`\
`    `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"witnesses %.4f and %.4f, outer [%.4f, %.4f] (numerical)"``,`\
`            ``show_lo``$``inner``, ``show_hi``$``inner``, ``show_lo``$``outer``, ``show_hi``$``outer``)``,`\
`    ``"[-0.200, 0.800] (exact, Lean)"`\
`  ``)``,`\
`  Balke_Pearl ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(`\
`    `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"[%.4f, %.4f]"``, `[`uc_balke_pearl_bounds`](https://sachsmc.github.io/uc-dag/r/reference/uc_balke_pearl_bounds.md)`(``p_show``)``$``ate_lo``, `[`uc_balke_pearl_bounds`](https://sachsmc.github.io/uc-dag/r/reference/uc_balke_pearl_bounds.md)`(``p_show``)``$``ate_hi``)``,`\
`    `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"[%.4f, %.4f]"``, `[`uc_balke_pearl_bounds`](https://sachsmc.github.io/uc-dag/r/reference/uc_balke_pearl_bounds.md)`(``p_star``)``$``ate_lo``, `[`uc_balke_pearl_bounds`](https://sachsmc.github.io/uc-dag/r/reference/uc_balke_pearl_bounds.md)`(``p_star``)``$``ate_hi``)`\
`  ``)``,`\
`  Pearl_IV_max ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(`\
`    `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"%.3f, %.3f"``, `[`uc_pearl_iv_check`](https://sachsmc.github.io/uc-dag/r/reference/uc_pearl_iv_check.md)`(``p_show``)``$``values``[``1``]``, `[`uc_pearl_iv_check`](https://sachsmc.github.io/uc-dag/r/reference/uc_pearl_iv_check.md)`(``p_show``)``$``values``[``2``]``)``,`\
`    `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"%.3f, %.3f"``, `[`uc_pearl_iv_check`](https://sachsmc.github.io/uc-dag/r/reference/uc_pearl_iv_check.md)`(``p_star``)``$``values``[``1``]``, `[`uc_pearl_iv_check`](https://sachsmc.github.io/uc-dag/r/reference/uc_pearl_iv_check.md)`(``p_star``)``$``values``[``2``]``)`\
`  ``)`\
`)`\
`knitr``::`[`kable`](https://rdrr.io/pkg/knitr/man/kable.html)`(``tbl_iv``, caption ``=`` ``"ATE calculations for two IV-compatible tables. The exact UC set for p* contains zero."``)`

| Distribution | Manski | Evans | UC | Balke_Pearl | Pearl_IV_max |
|:---|:---|:---|:---|:---|:---|
| showcase | \[-0.450, 0.550\] | \[-0.250, 0.350\] | witnesses -0.0833 and 0.1093, outer \[-0.0875, 0.1139\] (numerical) | \[0.0404, 0.0606\] | 0.556, 0.990 |
| p\* (true ATE = 0) | \[-0.200, 0.800\] | \[-0.200, 0.800\] | \[-0.200, 0.800\] (exact, Lean) | \[0.4400, 0.6400\] | 0.900, 0.900 |

ATE calculations for two IV-compatible tables. The exact UC set for p\*
contains zero. {.table}

## References

- Balke, A. and Pearl, J. (1997). Bounds on treatment effects from
  studies with imperfect compliance. *Journal of the American
  Statistical Association*, 92(439), 1171–1176.
- Bonet, B. (2001). Instrumentality tests revisited. *Proceedings of the
  17th Conference on Uncertainty in Artificial Intelligence (UAI)*,
  48–55.
- Evans, R. J. (2012). Graphical methods for inequality constraints in
  marginalized DAGs. *IEEE International Workshop on Machine Learning
  for Signal Processing*; arXiv:1209.2978.
- Manski, C. F. (1990). Nonparametric bounds on treatment effects.
  *American Economic Review*, 80(2), 319–323.
- Pearl, J. (1995). On the testability of causal models with latent and
  instrumental variables. *Proceedings of the 11th Conference on
  Uncertainty in Artificial Intelligence (UAI)*, 435–443.
- Sihag, S., Patra, P. and Pan, A. K. (2026). Full characterization of
  classicality in minimal no-input causal network: A noise-robust
  witness. arXiv:2612.00261.
