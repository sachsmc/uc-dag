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

This vignette summarizes the characterization of the binary model
$`(X, Y, Z) \in \{0, 1\}^3`$. It pairs the Lean 4 theorems
(`lean/UCConstraints/` in the source repository) with the R package
`ucbinary`, which decides membership with a certified branch-and-bound.
The two parts are complementary: Lean proves exact equivalences that
reduce the problem, and R decides the remaining finite-dimensional
existential question for a given $`p`$.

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
    **R (`uc_build_cuts`, exact rational facet enumeration with
    `rcdd`):** the $`256`$ inequalities reduce to **$`204`$ facets**
    ($`32`$ trivial and $`20`$ redundant). Under the order-$`64`$
    relabeling group of §2.1 they fall into **$`12`$ classes**; under
    the subgroup $`\mathbb{Z}_2^3 \rtimes \mathbb{Z}_2`$ of global
    bit-flips of $`X, Y, Z`$ and the swap $`Y \leftrightarrow Z`$ they
    fall into **$`24`$ orbits**
    ([`uc_symmetries()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_symmetries.md)),
    which the later sections use. An LP cross-check confirms that every
    facet is one of the 256 cuts, that none is redundant, and that the
    204 imply all 256 (`review/independent/chk_cuts.R` in the source
    repository). This reduction is not formalized in Lean.

    This is the same statement as Theorem 2 of Sihag, Patra and Pan
    (2026, arXiv:2612.00261): their classicality criterion — the
    existence of response-type distributions satisfying the
    supply–demand (Gale) inequalities — is exactly the existential over
    $`\alpha, \beta`$ above, and for binary variables their
    supply–demand system on $`K_{4,4}`$ is the $`256`$ cuts cell for
    cell. Their proof is a paper argument for finite partitions; here
    the statement is proved in Lean (`binary_UC_iff_cuts`) on top of the
    general reduction `inUCModel_iff_inUCBilinear`. See §2.2.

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

6.  **Deciding membership (R, `uc_certify`).** The outer existential has
    no closed form. R decides it by **spatial branch-and-bound over
    $`(\alpha, \beta)`$**:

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
    - `non_member`, with a lower bound on the L1 distance from $`p`$ to
      the model.
    - `unknown`, when the search budget runs out.

    By default the bounds are floating-point LPs (pruning threshold
    $`10^{-7}`$). With `exact = TRUE`, every pruning bound is re-derived
    in rational arithmetic, so `non_member` is rigorous.
    [`uc_membership_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_membership_check.md)
    first runs fast certificates and a heuristic witness search, then
    [`uc_certify()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_certify.md);
    if that returns `unknown`, it retries once in exact mode with a
    $`10^{-11}`$ threshold. A failed heuristic search is never reported
    as non-membership.

\
`cuts`` ``<-`` `[`uc_build_cuts`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_build_cuts.md)`(``)`\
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

### 2.1 The 256 cuts, the full relabeling group and the 12 classes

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
[`uc_symmetries_full()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_symmetries_full.md)
returns it, and
[`uc_symmetries()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_symmetries.md)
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
    [`uc_membership_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_membership_check.md)
    as the fast certificate
    [`uc_spp_witness_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_spp_witness_check.md)
    (§3), and it is formalized in Lean as `uc_spp_witness_nonneg` (with
    `uc_spp_disc_nonneg` and `sppW_pointMass`). It is **not** a complete
    characterization: neither work gives a quantifier-free description
    of the model.
4.  **Their symmetry group is the full relabeling group.** Their group
    of order $`64`$ is the group of §2.1;
    [`uc_symmetries()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_symmetries.md)
    is its order-$`16`$ subgroup.

The verification scripts and their outputs are in
`review/sihag-patra-pan-2026/` of the source repository.

## 3. Analytic Constraints Beyond Evans (2012) Theorem 4.2

| Result | Scope / Orbits | Lean 4 Theorem | What it Proves |
|----|----|----|----|
| **Evans Theorem 4.2 = Orbit 1** | Orbit `1` (`8` cuts) | `evansTheorem42_iff_evansSingleCell`, `inUCModel_implies_evansTheorem42` | Equivalent to the single-cell interventional inequalities $`p(\xi, y, z) \le P(Z(\xi)=z)\,P(Y(\xi)=y)`$ (`4` per $`\xi`$). |
| **Orbit 24 Diagonal Bound** | Orbit `24` | `uc_orbit24_diag_le` | Bounds the matching-response mass across both arms: $`\sum_r \alpha(r)\beta(r) \le p_{000} + p_{011} + p_{100} + p_{111}`$. |
| **Anti-Diagonal Cross-Ratio Law** | Full UC model (bilinear) | `antidiag_face_cross_ratio` | On the anti-diagonal face $`\{010, 001, 110, 101\}`$ with $`a,b,c,d > 0`$, UC forces $`a b = c d`$ (proved from the full bilinear model, not an orbit subset; permitted only in `full` mode by [`uc_certificate_allowed()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_certificate_allowed.md)). |
| **Incompleteness of Evans 4.2** | Witness `p4050` | `evansTheorem42_incomplete_for_UC` | $`p_{4050} = (0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0)`$ passes Evans 4.2 yet violates $`a b = c d`$. |
| **Non-Convexity of UC Model** | Midpoint on face | `ucModel_not_convex` | The midpoint of two UC-realizable anti-diagonal distributions violates $`a b = c d`$. |
| **Explicit `{Orbit 1, Orbit 7}` Polynomial** | Orbits `{1, 7}` (`5` cuts; exploratory IIS) | `uc_k159_poly` | Eliminates all $`6`$ latent variables from five cuts without square roots: $`p_{000} p_{110} \le U_{141} U_{143}`$ in an explicit polynomial regime. |
| **Incompleteness of `{Orbit 1, Orbit 24}`** | Witness `pK159` | `orbit24_incomplete_for_UC` | One pair $`(\alpha, \beta)`$ satisfies all 8 Orbit-1 and both Orbit-24 cuts for $`p_{K159}`$, yet $`p_{K159}`$ is not UC (refuted by `uc_k159_poly`). |
| **Singleton & `d175` `{1, 15, 17}` Cuts** | Orbits `14`, `{1, 15, 17}` | `uc_singleton_cut`, `uc_d175_cuts` | All $`16`$ singleton $`1\times 1`$ bilinear cuts, and a $`6`$-cut `{1, 15, 17}` system (exploratory IIS candidate for `d175`), as necessary conditions. |
| **Sihag–Patra–Pan Witness ($`W \ge 0`$)** | Full UC model (`64` relabelings) | `uc_spp_witness_nonneg` | Closed-form nonlinear inequality $`W = 2M(R + D - 2p_{101} - 2m) + G^2 \ge 0`$ across all $`64`$ symmetries ([`uc_spp_witness_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_spp_witness_check.md), certificate `"spp_w"`, floating-point), from Sihag, Patra & Pan (2026) Thm. 1. Proved in Lean (`BinaryCubeWitness.lean`, with the discriminant bound `uc_spp_disc_nonneg` and sharpness `sppW_pointMass`). Necessary but not complete, and derived from the full model, so permitted only in `full` mode by [`uc_certificate_allowed()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_certificate_allowed.md). |

## 4. Geometric Projections & Visualizations

To build geometric intuition, we plot four projections computed with
`ucbinary`. Every UC / non-UC classification in these figures is
certified by
[`uc_certify()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_certify.md)
and precomputed by `inst/scripts/certify_benchmarks.R`.

### 4.1 2D Observable Slices: Non-Convexity and the Evans 4.2 Gap

Consider the 2D family indexed by $`(x, y) = (p_{010}, p_{101})`$ with
$`p_{001} = 0.05`$, $`p_{110} = (1 - \varepsilon - 0.05) - x - y`$, and
symmetric diagonal mass $`p_{000} = p_{111} = \varepsilon / 2`$
($`p_{100} = p_{011} = 0`$).

- On the **anti-diagonal boundary face** ($`\varepsilon = 0`$, left
  panel), $`p_{110} = 0.95 - x - y`$. Evans 4.2 holds only on part of
  the triangle: on this face it reduces to
  $`\sqrt{p_{001}} + \sqrt{p_{010}} \le 1`$ and
  $`\sqrt{p_{101}} + \sqrt{p_{110}} \le 1`$, which holds on about a
  quarter of the triangle. Within that region,
  `antidiag_face_cross_ratio` collapses the UC model onto the curve
  $`0.05\,x = (0.95 - x - y)\,y`$. The midpoint of two realizable points
  falls off the curve, which illustrates non-convexity
  (`ucModel_not_convex`).
- In the **interior slice** ($`\varepsilon = 0.08`$, right panel), the
  certified classification shows how little of the Evans region is
  excluded by UC on this slice.

\
`op`` ``<-`` `[`par`](https://rdrr.io/r/graphics/par.html)`(``mfrow ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``1``, ``2``)``, mar ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``4.3``, ``4.3``, ``3.2``, ``1.2``)``, bg ``=`` ``"white"``)`\
\
`# --- Panel A: epsilon = 0 anti-diagonal face ---`\
[`plot`](https://rdrr.io/r/graphics/plot.default.html)`(``NA``, xlim ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``0``, ``0.97``)``, ylim ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``0``, ``0.97``)``,`\
`     xlab ``=`` `[`expression`](https://rdrr.io/r/base/expression.html)`(``p``[``"010"``]``)``, ylab ``=`` `[`expression`](https://rdrr.io/r/base/expression.html)`(``p``[``"101"``]``)``,`\
`     main ``=`` `[`expression`](https://rdrr.io/r/base/expression.html)`(``atop``(`[`paste`](https://rdrr.io/r/base/paste.html)`(``"Boundary Face ("``, ``epsilon`` ``==`` ``0``, ``")"``)``,`\
`                            `[`paste`](https://rdrr.io/r/base/paste.html)`(``p``[``"001"``]`` ``==`` ``0.05``, ``", "``, ``p``[``"110"``]`` ``==`` ``0.95`` ``-`` ``p``[``"010"``]`` ``-`` ``p``[``"101"``]``)``)``)``,`\
`     cex.main ``=`` ``0.95``)`\
`gx`` ``<-`` `[`seq`](https://rdrr.io/r/base/seq.html)`(``0``, ``0.95``, by ``=`` ``0.005``)`\
`ev_ok`` ``<-`` `[`outer`](https://rdrr.io/r/base/outer.html)`(``gx``, ``gx``, `[`Vectorize`](https://rdrr.io/r/base/Vectorize.html)`(``function``(``x``, ``y``)`` ``{`\
`  ``if`` ``(``x`` ``+`` ``y`` ``>`` ``0.95`` ``+`` ``1e-12``)`` `[`return`](https://rdrr.io/r/base/function.html)`(``NA_real_``)`\
`  `[`as.numeric`](https://rdrr.io/r/base/numeric.html)`(`[`uc_evans_bounds`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_evans_bounds.md)`(`[`c`](https://rdrr.io/r/base/c.html)`(``0``, ``0``, ``x``, ``0.95`` ``-`` ``x`` ``-`` ``y``, ``0.05``, ``y``, ``0``, ``0``)``)``$``ok``)`\
`}``)``)`\
[`image`](https://rdrr.io/r/graphics/image.html)`(``gx``, ``gx``, ``ev_ok``, col ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``"#FFFFFF"``, ``"#D6E4F0"``)``, breaks ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``-``0.5``, ``0.5``, ``1.5``)``, add ``=`` ``TRUE``)`\
[`polygon`](https://rdrr.io/r/graphics/polygon.html)`(`[`c`](https://rdrr.io/r/base/c.html)`(``0``, ``0.95``, ``0``)``, `[`c`](https://rdrr.io/r/base/c.html)`(``0``, ``0``, ``0.95``)``, border ``=`` ``"#3B5B8C"``, lwd ``=`` ``1.6``)`\
\
`# Exact UC curve: 0.05 * x = (0.95 - x - y) * y  =>  x = (0.95 - y) * y / (0.05 + y)`\
`yy`` ``<-`` `[`seq`](https://rdrr.io/r/base/seq.html)`(``0.001``, ``0.949``, length.out ``=`` ``400``)`\
`xx`` ``<-`` ``(``0.95`` ``-`` ``yy``)`` ``*`` ``yy`` ``/`` ``(``0.05`` ``+`` ``yy``)`\
`keep`` ``<-`` ``xx`` ``>=`` ``0`` ``&`` ``(``xx`` ``+`` ``yy``)`` ``<=`` ``0.95`` ``+`` ``1e-9`\
[`lines`](https://rdrr.io/r/graphics/lines.html)`(``xx``[``keep``]``, ``yy``[``keep``]``, col ``=`` ``"#C0392B"``, lwd ``=`` ``3``)`\
\
[`points`](https://rdrr.io/r/graphics/points.html)`(``0.45``, ``0.45``, pch ``=`` ``19``, col ``=`` ``"#1E8449"``, cex ``=`` ``1.35``)`\
[`text`](https://rdrr.io/r/graphics/text.html)`(``0.46``, ``0.44``, ``"anti_45_45 (UC)"``, pos ``=`` ``4``, cex ``=`` ``0.80``, col ``=`` ``"#1E8449"``, font ``=`` ``2``)`\
[`points`](https://rdrr.io/r/graphics/points.html)`(``0.40``, ``0.50``, pch ``=`` ``4``, col ``=`` ``"#C0392B"``, cex ``=`` ``1.4``, lwd ``=`` ``2.2``)`\
[`text`](https://rdrr.io/r/graphics/text.html)`(``0.41``, ``0.52``, ``"anti_40_50 (not UC)"``, pos ``=`` ``4``, cex ``=`` ``0.80``, col ``=`` ``"#C0392B"``, font ``=`` ``2``)`\
\
`# Two realizable points on the curve and their midpoint`\
`y1`` ``<-`` ``0.08``; ``x1`` ``<-`` ``(``0.95`` ``-`` ``y1``)`` ``*`` ``y1`` ``/`` ``(``0.05`` ``+`` ``y1``)`\
`y2`` ``<-`` ``0.70``; ``x2`` ``<-`` ``(``0.95`` ``-`` ``y2``)`` ``*`` ``y2`` ``/`` ``(``0.05`` ``+`` ``y2``)`\
[`segments`](https://rdrr.io/r/graphics/segments.html)`(``x1``, ``y1``, ``x2``, ``y2``, lty ``=`` ``2``, col ``=`` ``"#555555"``, lwd ``=`` ``1.2``)`\
[`points`](https://rdrr.io/r/graphics/points.html)`(`[`c`](https://rdrr.io/r/base/c.html)`(``x1``, ``x2``)``, `[`c`](https://rdrr.io/r/base/c.html)`(``y1``, ``y2``)``, pch ``=`` ``17``, col ``=`` ``"#1E8449"``, cex ``=`` ``1.15``)`\
[`points`](https://rdrr.io/r/graphics/points.html)`(``0.5`` ``*`` ``(``x1`` ``+`` ``x2``)``, ``0.5`` ``*`` ``(``y1`` ``+`` ``y2``)``, pch ``=`` ``18``, col ``=`` ``"#8E44AD"``, cex ``=`` ``1.4``)`\
[`text`](https://rdrr.io/r/graphics/text.html)`(``0.5`` ``*`` ``(``x1`` ``+`` ``x2``)``, ``0.5`` ``*`` ``(``y1`` ``+`` ``y2``)``, ``"Midpoint\n(not UC)"``, pos ``=`` ``2``, cex ``=`` ``0.78``, col ``=`` ``"#8E44AD"``)`\
\
[`legend`](https://rdrr.io/r/graphics/legend.html)`(``"topright"``,`\
`       legend ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``"Evans 4.2 holds"``, ``"Simplex triangle"``, ``"UC (curve ab = cd)"``, ``"UC-realizable"``, ``"Not UC (passes Evans)"``)``,`\
`       fill ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``"#D6E4F0"``, ``NA``, ``NA``, ``NA``, ``NA``)``, border ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``"#999999"``, ``NA``, ``NA``, ``NA``, ``NA``)``,`\
`       col ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``NA``, ``"#3B5B8C"``, ``"#C0392B"``, ``"#1E8449"``, ``"#C0392B"``)``,`\
`       lty ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``NA``, ``1``, ``1``, ``NA``, ``NA``)``, pch ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``NA``, ``NA``, ``NA``, ``19``, ``4``)``, lwd ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``NA``, ``1.6``, ``3``, ``NA``, ``2.2``)``,`\
`       bty ``=`` ``"n"``, cex ``=`` ``0.74``)`\
\
`# --- Panel B: epsilon = 0.08 interior slice (certified classification) ---`\
`s41`` ``<-`` ``bench``$``slices``$``fig41b`\
`cls41`` ``<-`` `[`ifelse`](https://rdrr.io/r/base/ifelse.html)`(``s41``$``certificate`` `[`%in%`](https://rdrr.io/r/base/match.html)` ``"evans"``, ``0L``,`\
`         `[`ifelse`](https://rdrr.io/r/base/ifelse.html)`(``s41``$``status`` ``==`` ``"non_member"``, ``1L``, `[`ifelse`](https://rdrr.io/r/base/ifelse.html)`(``s41``$``status`` ``==`` ``"member"``, ``2L``, ``3L``)``)``)`\
`xs`` ``<-`` `[`sort`](https://rdrr.io/r/base/sort.html)`(`[`unique`](https://rdrr.io/r/base/unique.html)`(``s41``$``x``)``)`\
`grid_res`` ``<-`` `[`matrix`](https://rdrr.io/r/base/matrix.html)`(``NA_integer_``, `[`length`](https://rdrr.io/r/base/length.html)`(``xs``)``, `[`length`](https://rdrr.io/r/base/length.html)`(``xs``)``)`\
`grid_res``[`[`cbind`](https://rdrr.io/r/base/cbind.html)`(``s41``$``i``, ``s41``$``j``)``]`` ``<-`` ``cls41`\
[`image`](https://rdrr.io/r/graphics/image.html)`(``xs``, ``xs``, ``grid_res``, zlim ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``0``, ``3``)``,`\
`      col ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``"#F7F7F7"``, ``"#C0392B"``, ``"#2E86C1"``, ``"#F5B041"``)``,`\
`      breaks ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``-``0.5``, ``0.5``, ``1.5``, ``2.5``, ``3.5``)``,`\
`      xlab ``=`` `[`expression`](https://rdrr.io/r/base/expression.html)`(``p``[``"010"``]``)``, ylab ``=`` `[`expression`](https://rdrr.io/r/base/expression.html)`(``p``[``"101"``]``)``,`\
`      main ``=`` `[`expression`](https://rdrr.io/r/base/expression.html)`(`[`paste`](https://rdrr.io/r/base/paste.html)`(``"Interior Slice ("``, ``epsilon`` ``==`` ``0.08``, ``"): Evans vs. UC"``)``)``)`\
[`lines`](https://rdrr.io/r/graphics/lines.html)`(`[`c`](https://rdrr.io/r/base/c.html)`(``0``, ``0.87``, ``0``, ``0``)``, `[`c`](https://rdrr.io/r/base/c.html)`(``0``, ``0``, ``0.87``, ``0``)``, col ``=`` ``"#555555"``, lwd ``=`` ``1.2``)`\
[`legend`](https://rdrr.io/r/graphics/legend.html)`(``"topright"``,`\
`       legend ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``"UC (certified)"``, ``"Not UC, passes Evans (certified)"``, ``"Unknown"``, ``"Fails Evans 4.2"``)``,`\
`       fill ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``"#2E86C1"``, ``"#C0392B"``, ``"#F5B041"``, ``"#F7F7F7"``)``,`\
`       border ``=`` ``"#666666"``, bty ``=`` ``"n"``, cex ``=`` ``0.76``)`

![2D observable slices (p010, p101): the Evans 4.2 region and the UC
model.](characterization_files/figure-html/fig-slice-2d-1.png)

2D observable slices (p010, p101): the Evans 4.2 region and the UC
model.

\
[`par`](https://rdrr.io/r/graphics/par.html)`(``op``)`

On the $`\varepsilon = 0.08`$ grid, 95 points pass Evans 4.2. Of these,
2 are certified non-UC and 0 are unknown; the rest are certified UC. An
earlier version of this figure classified points by a heuristic search
with 6 restarts; 29 of the 31 points it shaded as non-UC are in fact UC
(`review/independent-review-1.md` in the source repository, P3), so the
“crescent” it showed was an artifact of the search. The current
heuristic search alone, at 6 restarts, still finds no witness for 30 of
the certified-UC points, which is why
[`uc_membership_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_membership_check.md)
falls back to
[`uc_certify()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_certify.md).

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
`  ``cuts`` ``<-`` `[`uc_build_cuts`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_build_cuts.md)`(``)`\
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
`  ``res`` ``<-`` `[`uc_exact_st_check`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_exact_st_check.md)`(``p``, ``a0``, ``a1``, ``b0``, ``b1``)`\
`  ``if`` ``(``res``$``ok``)`` ``{`\
`    `[`points`](https://rdrr.io/r/graphics/points.html)`(``res``$``s``, ``res``$``t``, pch ``=`` ``19``, col ``=`` ``"#145A32"``, cex ``=`` ``1.3``)`\
`    `[`text`](https://rdrr.io/r/graphics/text.html)`(``res``$``s``, ``res``$``t``, `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``" (s*=%.2f, t*=%.2f)"``, ``res``$``s``, ``res``$``t``)``, pos ``=`` ``4``, cex ``=`` ``0.78``, col ``=`` ``"#145A32"``, font ``=`` ``2``)`\
`  ``}`\
`}`\
\
`op`` ``<-`` `[`par`](https://rdrr.io/r/graphics/par.html)`(``mfrow ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``1``, ``2``)``, mar ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``4.3``, ``4.3``, ``3.2``, ``1.0``)``, bg ``=`` ``"white"``)`\
`p_ok``   ``<-`` `[`uc_dist`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_dist.md)`(``0.02``, ``0``, ``0.04``, ``0.025``, ``0.04``, ``0.60``, ``0.275``, ``0``)`\
`p_k159`` ``<-`` `[`uc_dist`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_dist.md)`(``1``/``50``, ``0``, ``0``, ``1``/``40``, ``0``, ``3``/``5``, ``71``/``200``, ``0``)`\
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

\
`s43`` ``<-`` ``bench``$``slices``$``fig43`\
`cls43`` ``<-`` `[`ifelse`](https://rdrr.io/r/base/ifelse.html)`(``s43``$``certificate`` `[`%in%`](https://rdrr.io/r/base/match.html)` `[`c`](https://rdrr.io/r/base/c.html)`(``"k159"``, ``"evans"``)``, ``0L``,`\
`         `[`ifelse`](https://rdrr.io/r/base/ifelse.html)`(``s43``$``status`` ``==`` ``"non_member"``, ``1L``, `[`ifelse`](https://rdrr.io/r/base/ifelse.html)`(``s43``$``status`` ``==`` ``"member"``, ``2L``, ``3L``)``)``)`\
`us`` ``<-`` `[`sort`](https://rdrr.io/r/base/sort.html)`(`[`unique`](https://rdrr.io/r/base/unique.html)`(``s43``$``x``)``)`\
`mat_k`` ``<-`` `[`matrix`](https://rdrr.io/r/base/matrix.html)`(``NA_integer_``, `[`length`](https://rdrr.io/r/base/length.html)`(``us``)``, `[`length`](https://rdrr.io/r/base/length.html)`(``us``)``)`\
`mat_k``[`[`cbind`](https://rdrr.io/r/base/cbind.html)`(``s43``$``i``, ``s43``$``j``)``]`` ``<-`` ``cls43`\
\
[`par`](https://rdrr.io/r/graphics/par.html)`(``mar ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``4.3``, ``4.3``, ``3.0``, ``1.2``)``, bg ``=`` ``"white"``)`\
[`image`](https://rdrr.io/r/graphics/image.html)`(``us``, ``us``, ``mat_k``, zlim ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``0``, ``3``)``,`\
`      col ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``"#922B21"``, ``"#E6B0AA"``, ``"#D4EFDF"``, ``"#F5B041"``)``, breaks ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``-``0.5``, ``0.5``, ``1.5``, ``2.5``, ``3.5``)``,`\
`      xlab ``=`` `[`expression`](https://rdrr.io/r/base/expression.html)`(``p``[``"010"``]``)``, ylab ``=`` `[`expression`](https://rdrr.io/r/base/expression.html)`(``p``[``"001"``]``)``,`\
`      main ``=`` `[`expression`](https://rdrr.io/r/base/expression.html)`(`[`paste`](https://rdrr.io/r/base/paste.html)`(``"Orbit {1, 7} Hyperbola "``, ``U``[``"141"``]`` ``*`` ``U``[``"143"``]`` ``>=`` ``p``[``"000"``]`` ``*`` ``p``[``"110"``]``, ``" around "``, ``p``[``"K159"``]``)``)``)`\
\
`u_seq`` ``<-`` `[`seq`](https://rdrr.io/r/base/seq.html)`(``0``, ``0.05``, length.out ``=`` ``300``)`\
`v_hyp`` ``<-`` ``0.0005`` ``/`` ``(``0.02`` ``+`` ``u_seq``)`` ``-`` ``0.02`\
`keep_h`` ``<-`` ``v_hyp`` ``>=`` ``0`` ``&`` ``v_hyp`` ``<=`` ``0.05`\
[`lines`](https://rdrr.io/r/graphics/lines.html)`(``u_seq``[``keep_h``]``, ``v_hyp``[``keep_h``]``, col ``=`` ``"#4A0E0B"``, lwd ``=`` ``3``)`\
\
[`points`](https://rdrr.io/r/graphics/points.html)`(``0``, ``0``, pch ``=`` ``4``, col ``=`` ``"#FFFFFF"``, cex ``=`` ``1.5``, lwd ``=`` ``2.4``)`\
[`text`](https://rdrr.io/r/graphics/text.html)`(``0.0058``, ``0.0042``, ``"pK159 (0, 0): passes Evans + O24,\nrefuted by uc_k159_poly"``, pos ``=`` ``4``, cex ``=`` ``0.78``, col ``=`` ``"#4A0E0B"``, font ``=`` ``2``)`\
\
[`points`](https://rdrr.io/r/graphics/points.html)`(``0.04``, ``0.04``, pch ``=`` ``19``, col ``=`` ``"#196F3D"``, cex ``=`` ``1.4``)`\
[`text`](https://rdrr.io/r/graphics/text.html)`(``0.04``, ``0.04``, ``" p_ok (UC-realizable)"``, pos ``=`` ``2``, cex ``=`` ``0.80``, col ``=`` ``"#196F3D"``, font ``=`` ``2``)`\
\
[`legend`](https://rdrr.io/r/graphics/legend.html)`(``"right"``,`\
`       legend ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``"UC (certified)"``, ``"Passes uc_k159_poly, not UC (certified)"``, ``"Refuted by uc_k159_poly"``, ``"Unknown"``, ``"uc_k159_poly hyperbola"``)``,`\
`       fill ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``"#D4EFDF"``, ``"#E6B0AA"``, ``"#922B21"``, ``"#F5B041"``, ``NA``)``,`\
`       border ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``"#666666"``, ``"#666666"``, ``"#666666"``, ``"#666666"``, ``NA``)``,`\
`       col ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``NA``, ``NA``, ``NA``, ``NA``, ``"#4A0E0B"``)``, lty ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``NA``, ``NA``, ``NA``, ``NA``, ``1``)``, lwd ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``NA``, ``NA``, ``NA``, ``NA``, ``3``)``, bty ``=`` ``"n"``, cex ``=`` ``0.72``)`

![Observable (p010, p001) slice around pK159: refuted by uc_k159_poly
(dark red); passing uc_k159_poly but certified non-UC (red); certified
UC (green).](characterization_files/figure-html/fig-k159-slice-1.png)

Observable (p010, p001) slice around pK159: refuted by uc_k159_poly
(dark red); passing uc_k159_poly but certified non-UC (red); certified
UC (green).

Of the 222 grid points that pass `uc_k159_poly`, 24 are certified non-UC
(they lie between the polynomial and the full model), 0 are unknown, and
the rest are certified UC. These points lie on the face
$`p_{100} = p_{111} = 0`$, where a heuristic witness search is weakest.
In an earlier version of this figure (22 restarts, older search), 43 of
the 67 points shaded “fails full” were in fact UC. The current heuristic
search alone, at 22 restarts, finds no witness for 45 of the
certified-UC points.

### 4.4 The Sparse Benchmark: Gaps Between Evans 4.2 and UC

To test which orbit families and closed-form inequalities separate Evans
Theorem 4.2 from the UC model, we use a reproducible benchmark of sparse
distributions.

1.  **Why sparse Dirichlet draws?** Uniform `Dirichlet(1)` draws on
    $`\Delta_7`$ rarely land near the boundary between Evans 4.2 and UC:
    they either fail Evans 4.2 or lie well inside the UC model. Drawing
    $`1{,}000`$ distributions from `Dirichlet(0.12)` (`set.seed(999)`)
    concentrates mass on low-dimensional faces and edges, where the
    bilinear coupling binds.
2.  **Certified classification.** 643 of the 1,000 draws pass Evans 4.2.
    Each of them, together with the hand-built `anti_40_50` and
    `p_diag`, is classified by
    [`uc_membership_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_membership_check.md).
    That gives **32 certified gaps**: distributions that pass Evans 4.2
    but are not UC.
3.  **History.** The first version of this benchmark screened candidates
    with a multi-start alternating LP (residual $`> 10^{-4}`$). It
    flagged 28 candidates, of which 26 are gaps (`g335` and `g483` are
    UC), and it missed six gaps (`g14, g74, g710, g754, g838, g848`).
    These have cells of mass $`10^{-20}`$ to $`10^{-8}`$, and their
    certified distance to the UC model is tiny (table below). `g74` is
    the most delicate: its distance lies between the witness tolerance
    ($`10^{-10}`$) and the default pruning threshold ($`10^{-7}`$). The
    floating-point search therefore returns `unknown`, and
    [`uc_membership_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_membership_check.md)
    escalates to exact rational arithmetic, which certifies a distance
    of at least 2.88e-10. (The floating-point independent check in
    `review/independent/` had first classified `g74` as UC, on the
    strength of a slightly negative LP residual.)
4.  **Specificity.** The certified procedure is checked against five
    sets of true UC distributions (§5.3): interior draws, deterministic
    kernels, faces, near-boundary points, and the UC points of the two
    slices. It never reports `non_member` for any of them.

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
`knitr``::`[`kable`](https://rdrr.io/pkg/knitr/man/kable.html)`(``gaps_tab``, row.names ``=`` ``FALSE``, align ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``"l"``, ``"l"``, ``"r"``, ``"r"``)``,`\
`             caption ``=`` ``"The certified gaps with the smallest L1 distance to the UC model (certified lower bound, truncated downward)."``)`

| name | certificate | distance_lb | nodes |
|:-----|:------------|------------:|------:|
| g74  | bnb_exact   |    2.88e-10 |   198 |
| g754 | bnb         |    1.01e-07 |   777 |
| g714 | bnb         |    1.19e-07 |   481 |
| g14  | bnb         |    3.28e-07 |   100 |
| g710 | bnb         |    3.65e-07 |   738 |
| g741 | bnb         |    1.21e-06 |  4004 |
| g664 | bnb         |    2.99e-06 |  2647 |
| g848 | bnb         |    4.74e-06 |    58 |

The certified gaps with the smallest L1 distance to the UC model
(certified lower bound, truncated downward). {.table}

Every non-membership verdict above is also re-derived **in exact
rational arithmetic** (`uc_certify(exact = TRUE)`, no floating-point
certificates), together with the slice points of §4.1 and §4.3 that are
not refuted by Evans 4.2: 61 of 61 are certified `non_member` in exact
arithmetic.

The figure below shows seven representative distributions from this
benchmark, including `g335` (UC, but flagged by the original screen),
together with their certified verdicts under nested constraint families.
The verdicts use the cuts alone, with no side certificates.

\
`P_mat`` ``<-`` ``bench``$``anatomy``$``P`\
`cell_names`` ``<-`` `[`c`](https://rdrr.io/r/base/c.html)`(``"000"``, ``"100"``, ``"010"``, ``"110"``, ``"001"``, ``"101"``, ``"011"``, ``"111"``)`\
[`colnames`](https://rdrr.io/r/base/colnames.html)`(``P_mat``)`` ``<-`` ``cell_names`\
`status_mat`` ``<-`` ``bench``$``anatomy``$``status`\
`test_names`` ``<-`` `[`c`](https://rdrr.io/r/base/c.html)`(``"Evans\n4.2"``, ``"uc_k159\npoly"``, ``"Decoupled\n104"``, ``"Relaxation\n126"``, ``"UC\n(certified)"``)`\
`ok_mat`` ``<-`` `[`matrix`](https://rdrr.io/r/base/matrix.html)`(`[`match`](https://rdrr.io/r/base/match.html)`(``status_mat``, `[`c`](https://rdrr.io/r/base/c.html)`(``"fails"``, ``"non_member"``, ``"unknown"``, ``"passes"``, ``"member"``)``)``, `[`nrow`](https://rdrr.io/r/base/nrow.html)`(``status_mat``)``)`\
`S_num`` ``<-`` `[`ifelse`](https://rdrr.io/r/base/ifelse.html)`(``ok_mat`` ``<=`` ``2``, ``0L``, `[`ifelse`](https://rdrr.io/r/base/ifelse.html)`(``ok_mat`` ``==`` ``3``, ``1L``, ``2L``)``)`\
`L_txt`` ``<-`` `[`matrix`](https://rdrr.io/r/base/matrix.html)`(`[`c`](https://rdrr.io/r/base/c.html)`(``fails ``=`` ``"FAIL"``, non_member ``=`` ``"not UC"``, unknown ``=`` ``"unknown"``, passes ``=`` ``"PASS"``, member ``=`` ``"UC"``)``[``status_mat``]``,`\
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
`      main ``=`` ``"Certified Verdicts by Constraint Family"``)`\
[`axis`](https://rdrr.io/r/graphics/axis.html)`(``1``, at ``=`` ``1``:`[`ncol`](https://rdrr.io/r/base/nrow.html)`(``S_num``)``, labels ``=`` ``test_names``, cex.axis ``=`` ``0.76``, padj ``=`` ``0.4``, tick ``=`` ``FALSE``)`\
[`axis`](https://rdrr.io/r/graphics/axis.html)`(``2``, at ``=`` ``1``:`[`nrow`](https://rdrr.io/r/base/nrow.html)`(``S_num``)``, labels ``=`` `[`rev`](https://rdrr.io/r/base/rev.html)`(`[`rownames`](https://rdrr.io/r/base/colnames.html)`(``status_mat``)``)``, las ``=`` ``1``, cex.axis ``=`` ``0.85``)`\
[`abline`](https://rdrr.io/r/graphics/abline.html)`(``h ``=`` `[`seq`](https://rdrr.io/r/base/seq.html)`(``0.5``, `[`nrow`](https://rdrr.io/r/base/nrow.html)`(``S_num``)`` ``+`` ``0.5``, by ``=`` ``1``)``, col ``=`` ``"white"``, lwd ``=`` ``2``)`\
[`abline`](https://rdrr.io/r/graphics/abline.html)`(``v ``=`` `[`seq`](https://rdrr.io/r/base/seq.html)`(``0.5``, `[`ncol`](https://rdrr.io/r/base/nrow.html)`(``S_num``)`` ``+`` ``0.5``, by ``=`` ``1``)``, col ``=`` ``"white"``, lwd ``=`` ``2``)`\
`for`` ``(``r`` ``in`` ``1``:`[`nrow`](https://rdrr.io/r/base/nrow.html)`(``S_num``)``)`` ``for`` ``(``c`` ``in`` ``1``:`[`ncol`](https://rdrr.io/r/base/nrow.html)`(``S_num``)``)`` ``{`\
`  `[`text`](https://rdrr.io/r/graphics/text.html)`(``c``, ``r``, ``L_plot``[``c``, ``r``]``, cex ``=`` ``0.74``, font ``=`` ``2``, col ``=`` `[`ifelse`](https://rdrr.io/r/base/ifelse.html)`(``S_plot``[``c``, ``r``]`` ``==`` ``2L``, ``"#145A32"``, ``"#78281F"``)``)`\
`}`\
[`box`](https://rdrr.io/r/graphics/box.html)`(``)`

![Left: 8-cell probability profiles of representative benchmark
distributions. Right: certified verdicts across nested constraint
families.](characterization_files/figure-html/fig-gap-anatomy-1.png)

Left: 8-cell probability profiles of representative benchmark
distributions. Right: certified verdicts across nested constraint
families.

\
[`par`](https://rdrr.io/r/graphics/par.html)`(``op``)`

### 4.5 Latent Dimension Reduction and Gap Detection by Orbit Family

Applied directly to the factorization
$`p(x,y,z) = \sum \alpha(r_Z)\beta(r_Y)q(r_Z,r_Y)(x)`$, cylindrical
algebraic decomposition (CAD) would have to eliminate **$`22`$ real
latent parameters** ($`3`$ for $`\alpha`$, $`3`$ for $`\beta`$, $`16`$
for $`q`$). CAD’s cost grows doubly exponentially in the number of
variables. The reduction chain of §2 eliminates $`q`$ (cuts), then $`t`$
(Fourier–Motzkin), then $`s`$ (for fixed $`(a_0, a_1, b_0, b_1)`$),
leaving a 4-dimensional existential question, which
[`uc_certify()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_certify.md)
decides. The closed-form IIS rules use no latent variables, but they are
necessary conditions only, not a characterization.

\
`op`` ``<-`` `[`par`](https://rdrr.io/r/graphics/par.html)`(``mfrow ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``1``, ``2``)``, mar ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``4.5``, ``9.5``, ``3.0``, ``1.5``)``, bg ``=`` ``"white"``)`\
\
`stages`` ``<-`` `[`rev`](https://rdrr.io/r/base/rev.html)`(`[`c`](https://rdrr.io/r/base/c.html)`(`\
`  ``"Raw UC model\n(naive CAD)"``,`\
`  ``"Bilinear + 204 cuts\n(q eliminated)"``,`\
`  ``"5D Fourier-Motzkin\n(t eliminated)"``,`\
`  ``"4D outer problem\n(s eliminated)"``,`\
`  ``"Closed-form IIS rules\n(necessary only)"`\
`)``)`\
`n_vars`` ``<-`` `[`rev`](https://rdrr.io/r/base/rev.html)`(`[`c`](https://rdrr.io/r/base/c.html)`(``22``, ``6``, ``5``, ``4``, ``0``)``)`\
`cols_a`` ``<-`` `[`rev`](https://rdrr.io/r/base/rev.html)`(`[`c`](https://rdrr.io/r/base/c.html)`(``"#C0392B"``, ``"#E67E22"``, ``"#F1C40F"``, ``"#2E86C1"``, ``"#AAB7B8"``)``)`\
`bp`` ``<-`` `[`barplot`](https://rdrr.io/r/graphics/barplot.html)`(``n_vars``, names.arg ``=`` ``stages``, horiz ``=`` ``TRUE``, las ``=`` ``1``, col ``=`` ``cols_a``,`\
`              xlim ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``0``, ``30``)``, xlab ``=`` ``"Remaining latent real variables"``,`\
`              main ``=`` ``"Latent Dimension Reduction"``, cex.names ``=`` ``0.80``)`\
[`text`](https://rdrr.io/r/graphics/text.html)`(``n_vars`` ``+`` ``0.6``, ``bp``, labels ``=`` `[`paste`](https://rdrr.io/r/base/paste.html)`(``n_vars``, ``"vars"``)``, pos ``=`` ``4``, cex ``=`` ``0.82``, font ``=`` ``2``, xpd ``=`` ``TRUE``)`\
\
[`par`](https://rdrr.io/r/graphics/par.html)`(``mar ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``4.5``, ``11.5``, ``3.0``, ``2.2``)``)`\
`R_rel`` ``<-`` ``bench``$``relaxations`\
`fam_order`` ``<-`` `[`c`](https://rdrr.io/r/base/c.html)`(``"Orbit 1 (Evans 4.2)"``, ``"uc_k159_poly"``, ``"Orbits 1 + 24"``, ``"Orbits 1 + 7"``,`\
`               ``"9 decoupled orbits (104)"``, ``"104 + Orbit 24 (106)"``, ``"126-cut relaxation"``, ``"All 204 cuts"``)`\
`caught`` ``<-`` `[`colSums`](https://rdrr.io/r/base/colSums.html)`(``R_rel``[``, ``fam_order``]`` ``==`` ``"fails"``)`\
`cols_b`` ``<-`` `[`c`](https://rdrr.io/r/base/c.html)`(``"#BDC3C7"``, ``"#58D68D"``, ``"#5DADE2"``, ``"#2E86C1"``, ``"#2874A6"``, ``"#1F618D"``, ``"#1B4F72"``, ``"#145A32"``)`\
`bp2`` ``<-`` `[`barplot`](https://rdrr.io/r/graphics/barplot.html)`(`[`rev`](https://rdrr.io/r/base/rev.html)`(``caught``)``, names.arg ``=`` `[`rev`](https://rdrr.io/r/base/rev.html)`(``fam_order``)``, horiz ``=`` ``TRUE``, las ``=`` ``1``, col ``=`` `[`rev`](https://rdrr.io/r/base/rev.html)`(``cols_b``)``,`\
`               xlim ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``0``, ``n_gaps`` ``*`` ``1.35``)``, xlab ``=`` `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"Benchmark gaps detected (out of %d)"``, ``n_gaps``)``,`\
`               main ``=`` ``"Gap Detection by Constraint Family"``, cex.names ``=`` ``0.80``)`\
[`text`](https://rdrr.io/r/graphics/text.html)`(`[`rev`](https://rdrr.io/r/base/rev.html)`(``caught``)`` ``+`` ``0.6``, ``bp2``, labels ``=`` `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"%d / %d"``, `[`rev`](https://rdrr.io/r/base/rev.html)`(``caught``)``, ``n_gaps``)``, pos ``=`` ``4``, cex ``=`` ``0.82``, font ``=`` ``2``, xpd ``=`` ``TRUE``)`

![Left: latent variables remaining at each step. Right: certified
detection of the benchmark gaps by each constraint family (cuts only, no
side
certificates).](characterization_files/figure-html/fig-cad-and-coverage-1.png)

Left: latent variables remaining at each step. Right: certified
detection of the benchmark gaps by each constraint family (cuts only, no
side certificates).

\
[`par`](https://rdrr.io/r/graphics/par.html)`(``op``)`

## 5. Worked Examples Using `ucbinary`

### 5.1 Checking Distributions and Recovering Witnesses

\
`# 1. UC-realizable anti-diagonal distribution: p010 * p001 = 0.45 * 0.05 = p110 * p101 = 0.05 * 0.45`\
`p_4545`` ``<-`` `[`uc_dist`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_dist.md)`(``0``, ``0``, ``0.45``, ``0.05``, ``0.05``, ``0.45``, ``0``, ``0``)`\
`res_4545`` ``<-`` `[`uc_membership_check`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_membership_check.md)`(``p_4545``)`\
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
`p_4050`` ``<-`` `[`uc_dist`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_dist.md)`(``0``, ``0``, ``0.40``, ``0.05``, ``0.05``, ``0.50``, ``0``, ``0``)`\
`r_4050`` ``<-`` `[`uc_membership_check`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_membership_check.md)`(``p_4050``)`\
[`cat`](https://rdrr.io/r/base/cat.html)`(``"\nanti_40_50 Evans 4.2 ok:"``, `[`uc_evans_bounds`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_evans_bounds.md)`(``p_4050``)``$``ok``, ``"| status:"``, ``r_4050``$``status``,`\
`    ``"| certificate:"``, ``r_4050``$``certificate``, ``"\n"``)`

    ## 
    ## anti_40_50 Evans 4.2 ok: TRUE | status: non_member | certificate: cross_ratio

\
`# 3. Lean witness pK159: passes Evans 4.2 AND Orbit 24, refuted by uc_k159_poly`\
`p_k159`` ``<-`` `[`uc_dist`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_dist.md)`(``1``/``50``, ``0``, ``0``, ``1``/``40``, ``0``, ``3``/``5``, ``71``/``200``, ``0``)`\
`res_k159`` ``<-`` `[`uc_membership_check`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_membership_check.md)`(``p_k159``)`\
[`cat`](https://rdrr.io/r/base/cat.html)`(``"\npK159 Evans 4.2 ok:"``, `[`uc_evans_bounds`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_evans_bounds.md)`(``p_k159``)``$``ok``, ``"| status:"``, ``res_k159``$``status``,`\
`    ``"| certificate:"``, ``res_k159``$``certificate``, ``"\n"``)`

    ## 
    ## pK159 Evans 4.2 ok: TRUE | status: non_member | certificate: k159

\
`# 4. The same, certified by branch-and-bound alone in exact rational arithmetic`\
`r_exact`` ``<-`` `[`uc_certify`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_certify.md)`(``gmp``::`[`as.bigq`](https://rdrr.io/pkg/gmp/man/bigrational.html)`(`[`c`](https://rdrr.io/r/base/c.html)`(``"1/50"``, ``"0"``, ``"0"``, ``"1/40"``, ``"0"``, ``"3/5"``, ``"71/200"``, ``"0"``)``)``, exact ``=`` ``TRUE``)`\
[`cat`](https://rdrr.io/r/base/cat.html)`(``"pK159 exact branch-and-bound:"``, ``r_exact``$``status``, ``"| certified L1 distance >="``,`\
`    `[`signif`](https://rdrr.io/r/base/Round.html)`(``r_exact``$``distance_lb``, ``3``)``, ``"\n"``)`

    ## pK159 exact branch-and-bound: non_member | certified L1 distance >= 0.00333

### 5.2 Orbit-Subset Relaxations vs. the Full Model

Across the 32 certified gaps of §4.4, the number caught by each family
(cuts only, certified) is:

- `Orbit 1` (`8` cuts, Evans 4.2): 0 / 32 (zero by construction: every
  gap passes Evans 4.2).
- `uc_k159_poly` (closed form): 4 / 32.
- `Orbits 1 + 24`: 11 / 32; `Orbits 1 + 7`: 24 / 32.
- `9` decoupled orbits (`104` cuts): 25 / 32; adding Orbit 24 (`106`
  cuts): 26 / 32 (missed: g300, g710, g714, g741, g855, g976).
- `126`-cut relaxation (`106` + Orbits `{17, 14, 21}`): 29 / 32 (missed:
  g300, g710, g976). It is not closed under the full order-64 relabeling
  group (§2.1).
- All `204` cuts (the UC model): 32 / 32. This column uses the transport
  formulation of
  [`uc_certify()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_certify.md),
  the classification of record. In cut form, at the acceptance tolerance
  $`10^{-10}`$ on total cut violation, `g74` (L1 distance to UC about
  $`10^{-9}`$) cannot be separated from the model, because the two
  residuals are different measures.

The counts are monotone in the family, as they must be: a superset of
cuts catches every gap that a subset catches. 1 verdict is unknown
within the search budget and not counted as caught (g74 under Orbits 1 +
24). For example, `g300` passes the 126-cut relaxation, and its
relaxation witness is not a UC realization:

\
[`set.seed`](https://rdrr.io/r/base/Random.html)`(``999``)`\
`draws`` ``<-`` `[`lapply`](https://rdrr.io/r/base/lapply.html)`(``1``:``1000``, ``function``(``k``)`` ``{`` ``p`` ``<-`` `[`rgamma`](https://rdrr.io/r/stats/GammaDist.html)`(``8``, ``0.12``)``; ``p`` ``/`` `[`sum`](https://rdrr.io/r/base/sum.html)`(``p``)`` ``}``)`\
`g300`` ``<-`` ``draws``[[``300``]``]`\
`r_rel`` ``<-`` `[`uc_membership_check`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_membership_check.md)`(``g300``, mode ``=`` ``"relaxation_126"``)`\
`r_full`` ``<-`` `[`uc_membership_check`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_membership_check.md)`(``g300``)`\
[`cat`](https://rdrr.io/r/base/cat.html)`(``"g300 relaxation_126:"``, ``r_rel``$``status``,`\
`    ``"| transport LP error of its witness ="``, `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"%.6f"``, ``r_rel``$``verification``$``lp_l_inf_error``)``, ``"\n"``)`

    ## g300 relaxation_126: passes | transport LP error of its witness = 0.001198

\
[`cat`](https://rdrr.io/r/base/cat.html)`(``"g300 UC model      :"``, ``r_full``$``status``, ``"| certificate:"``, ``r_full``$``certificate``,`\
`    ``"| L1 distance to UC >="``, `[`signif`](https://rdrr.io/r/base/Round.html)`(``r_full``$``distance_lb``, ``3``)``, ``"\n"``)`

    ## g300 UC model      : non_member | certificate: bnb | L1 distance to UC >= 0.000193

### 5.3 Specificity on True UC Distributions

The table reports, for five sets of true UC distributions:

- how often the certified procedure answers `non_member` (it must never
  do so) or `unknown`;
- how often the heuristic witness search alone fails to find a witness,
  at 6 and 25 restarts (and at 200 for the near-boundary set S4).

The sets are: **S1**, 200
[`uc_sample_true()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_sample_true.md)
draws (interior kernels); **S2**, 300 draws with deterministic 0/1
kernels; **S3**, 100 draws on faces (exact zeros in $`\alpha`$,
$`\beta`$); **S4**, 26 near-boundary points, one per original benchmark
gap, $`(1-\lambda)g + \lambda\cdot\text{uniform}`$ just inside the
model; **S5**, the certified-UC points of the two slices in §4.

\
`sp`` ``<-`` ``bench``$``specificity`\
[`names`](https://rdrr.io/r/base/names.html)`(``sp``)`` ``<-`` `[`c`](https://rdrr.io/r/base/c.html)`(``"set"``, ``"n"``, ``"certified non_member"``, ``"certified unknown"``, ``"certified member"``,`\
`               ``"heuristic miss (6)"``, ``"heuristic miss (25)"``, ``"heuristic miss (200)"``)`\
`knitr``::`[`kable`](https://rdrr.io/pkg/knitr/man/kable.html)`(``sp``, row.names ``=`` ``FALSE``)`

| set | n | certified non_member | certified unknown | certified member | heuristic miss (6) | heuristic miss (25) | heuristic miss (200) |
|:---|---:|---:|---:|---:|---:|---:|---:|
| S1 | 200 | 0 | 0 | 200 | 0 | 0 | NA |
| S2 | 300 | 0 | 0 | 300 | 6 | 0 | NA |
| S3 | 100 | 0 | 0 | 100 | 8 | 7 | NA |
| S4 | 26 | 0 | 0 | 26 | 19 | 19 | 18 |
| S5 | 291 | 0 | 0 | 291 | 184 | 52 | NA |

A small live check:

\
`true_draws`` ``<-`` `[`uc_sample_true`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_sample_true.md)`(``30L``, alpha_shape ``=`` ``0.2``, seed ``=`` ``321``)`\
`st`` ``<-`` `[`vapply`](https://rdrr.io/r/base/lapply.html)`(``true_draws``, ``function``(``d``)`` `[`uc_membership_check`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_membership_check.md)`(``d``$``p``)``$``status``, `[`character`](https://rdrr.io/r/base/character.html)`(``1``)``)`\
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
  - [`uc_ate_bracket()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_ate_bracket.md)
    brackets the largest and the smallest ATE by branch-and-bound. The
    **inner** value is attained by a verified realization; the **outer**
    value is a relaxation bound that no realization exceeds (rigorous
    with `exact = TRUE`). These replace the earlier “sharp” bounds,
    which came from a heuristic search and could be too narrow.
  - `uc_ate_feasible(p, delta)` decides a single $`\delta`$.
  - `uc_ate_gap_certify(p, lo, hi)` certifies that no realization has an
    ATE in $`[lo, hi]`$.
  - [`uc_ate_bounds()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_ate_bounds.md)
    combines the two brackets with gap certification on a grid. It
    reports `disconnected = TRUE` only when a certified gap lies between
    two witnessed values. Connectedness itself is not certified.
- **Disconnected identification and strict tightness (Lean:
  `p4545_ate_iff`, `uc_ate_strictly_tighter_than_evans`).** Because the
  UC model is not convex, the set of ATE values compatible with a
  realizable distribution need not be an interval. On `anti_45_45`,
  Evans 4.2 allows all of $`[-0.80, 0.00]`$, whereas UC restricts the
  ATE to the **two-point set $`\{-0.80, 0.00\}`$**. For generic interior
  draws the UC interval can be strictly narrower than the Evans
  interval; draw 3 below is an example.

\
`b45`` ``<-`` ``bench``$``ate``$``bounds``$``anti_45_45`\
[`cat`](https://rdrr.io/r/base/cat.html)`(``"anti_45_45 Evans ATE :"``, `[`round`](https://rdrr.io/r/base/Round.html)`(``b45``$``evans_bounds``, ``3``)``, ``"\n"``)`

    ## anti_45_45 Evans ATE : -0.8 0

\
[`cat`](https://rdrr.io/r/base/cat.html)`(``"anti_45_45 UC extremes (witnessed):"``, `[`round`](https://rdrr.io/r/base/Round.html)`(``b45``$``inner``, ``4``)``, ``"\n"``)`

    ## anti_45_45 UC extremes (witnessed): -0.8 0

\
[`cat`](https://rdrr.io/r/base/cat.html)`(``"anti_45_45 certified gaps:"``, `[`vapply`](https://rdrr.io/r/base/lapply.html)`(``b45``$``certified_gaps``, ``function``(``g``)`` `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"[%.4f, %.4f]"``, ``g``[``1``]``, ``g``[``2``]``)``, ``""``)``,`\
`    ``"| disconnected ="``, ``b45``$``disconnected``, ``"\n"``)`

    ## anti_45_45 certified gaps: [-0.7999, -0.0001] | disconnected = TRUE

\
`b3`` ``<-`` ``bench``$``ate``$``bounds``[[``"UC draw 3"``]``]`\
[`cat`](https://rdrr.io/r/base/cat.html)`(`[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"\nInterior UC draw #3 (true ATE = %.3f):\n  Evans bounds : [%.4f, %.4f]\n  UC inner     : [%.4f, %.4f]\n  UC outer     : [%.4f, %.4f]\n"``,`\
`            ``b3``$``true_ate``, ``b3``$``evans_bounds``[``1``]``, ``b3``$``evans_bounds``[``2``]``, ``b3``$``inner``[``1``]``, ``b3``$``inner``[``2``]``, ``b3``$``outer``[``1``]``, ``b3``$``outer``[``2``]``)``)`

    ## 
    ## Interior UC draw #3 (true ATE = 0.667):
    ##   Evans bounds : [-0.1684, 0.8316]
    ##   UC inner     : [-0.0801, 0.8315]
    ##   UC outer     : [-0.0802, 0.8316]

### 6.2 Visualizing UC ATE Sets vs. Evans Theorem 4.2

\
`op`` ``<-`` `[`par`](https://rdrr.io/r/graphics/par.html)`(``mfrow ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``1``, ``2``)``, bg ``=`` ``"white"``)`\
\
`# Panel A: certified feasibility status of each delta for draw 3`\
[`par`](https://rdrr.io/r/graphics/par.html)`(``mar ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``4.3``, ``4.5``, ``3.2``, ``1.2``)``)`\
`prof`` ``<-`` ``bench``$``ate``$``profile3`\
`st_col`` ``<-`` `[`c`](https://rdrr.io/r/base/c.html)`(``feasible ``=`` ``"#1E8449"``, infeasible ``=`` ``"#C0392B"``, unknown ``=`` ``"#F5B041"``)`\
[`plot`](https://rdrr.io/r/graphics/plot.default.html)`(``prof``$``delta``, `[`rep`](https://rdrr.io/r/base/rep.html)`(``1``, `[`nrow`](https://rdrr.io/r/base/nrow.html)`(``prof``)``)``, pch ``=`` ``19``, cex ``=`` ``1.3``, col ``=`` ``st_col``[``prof``$``status``]``, ylim ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``0.6``, ``1.4``)``, yaxt ``=`` ``"n"``,`\
`     xlim ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``b3``$``evans_bounds``[``1``]`` ``-`` ``0.05``, ``b3``$``evans_bounds``[``2``]`` ``+`` ``0.05``)``,`\
`     xlab ``=`` `[`expression`](https://rdrr.io/r/base/expression.html)`(`[`paste`](https://rdrr.io/r/base/paste.html)`(``"Candidate ATE "``, ``delta`` ``==`` ``P``(``Y``(``1``)``==``1``)`` ``-`` ``P``(``Y``(``0``)``==``1``)``)``)``, ylab ``=`` ``""``,`\
`     main ``=`` ``"Certified ATE Feasibility (UC Draw #3)"``)`\
[`abline`](https://rdrr.io/r/graphics/abline.html)`(``v ``=`` ``b3``$``evans_bounds``, lty ``=`` ``3``, col ``=`` ``"#5DADE2"``, lwd ``=`` ``1.8``)`\
[`abline`](https://rdrr.io/r/graphics/abline.html)`(``v ``=`` ``b3``$``inner``, lty ``=`` ``1``, col ``=`` ``"#1E8449"``, lwd ``=`` ``1.4``)`\
[`points`](https://rdrr.io/r/graphics/points.html)`(``b3``$``true_ate``, ``1.25``, pch ``=`` ``8``, col ``=`` ``"#145A32"``, cex ``=`` ``1.4``, lwd ``=`` ``2.0``)`\
[`legend`](https://rdrr.io/r/graphics/legend.html)`(``"bottomright"``,`\
`       legend ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``"Feasible (witnessed)"``, ``"Infeasible (certified)"``, ``"Unknown"``, ``"Evans 4.2 bounds"``, ``"UC bounds (inner = outer to 1e-4)"``, ``"True generator ATE"``)``,`\
`       col ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``"#1E8449"``, ``"#C0392B"``, ``"#F5B041"``, ``"#5DADE2"``, ``"#1E8449"``, ``"#145A32"``)``,`\
`       pch ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``19``, ``19``, ``19``, ``NA``, ``NA``, ``8``)``, lty ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``NA``, ``NA``, ``NA``, ``3``, ``1``, ``NA``)``, lwd ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``NA``, ``NA``, ``NA``, ``1.8``, ``1.4``, ``2``)``,`\
`       bty ``=`` ``"n"``, cex ``=`` ``0.74``)`\
\
`# Panel B: interval comparison across the cases`\
[`par`](https://rdrr.io/r/graphics/par.html)`(``mar ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``4.3``, ``8.2``, ``3.2``, ``1.5``)``)`\
`res_cases`` ``<-`` ``bench``$``ate``$``bounds`\
`nc`` ``<-`` `[`length`](https://rdrr.io/r/base/length.html)`(``res_cases``)`\
[`plot`](https://rdrr.io/r/graphics/plot.default.html)`(``NA``, xlim ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``-``1``, ``1``)``, ylim ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``-``2.4``, ``nc`` ``+`` ``0.6``)``, axes ``=`` ``FALSE``,`\
`     xlab ``=`` ``"ATE = P(Y(1)=1) - P(Y(0)=1)"``, ylab ``=`` ``""``,`\
`     main ``=`` ``"Evans 4.2 vs. UC ATE Brackets"``)`\
[`axis`](https://rdrr.io/r/graphics/axis.html)`(``1``)`\
[`axis`](https://rdrr.io/r/graphics/axis.html)`(``2``, at ``=`` ``nc``:``1``, labels ``=`` `[`names`](https://rdrr.io/r/base/names.html)`(``res_cases``)``, las ``=`` ``1``, cex.axis ``=`` ``0.85``)`\
[`abline`](https://rdrr.io/r/graphics/abline.html)`(``v ``=`` ``0``, lty ``=`` ``3``, col ``=`` ``"#888888"``)`\
`for`` ``(``k`` ``in`` `[`seq_len`](https://rdrr.io/r/base/seq.html)`(``nc``)``)`` ``{`\
`  ``yy`` ``<-`` ``nc`` ``-`` ``k`` ``+`` ``1`\
`  ``rc`` ``<-`` ``res_cases``[[``k``]``]`\
`  `[`segments`](https://rdrr.io/r/graphics/segments.html)`(``rc``$``evans_bounds``[``1``]``, ``yy`` ``+`` ``0.14``, ``rc``$``evans_bounds``[``2``]``, ``yy`` ``+`` ``0.14``, lwd ``=`` ``5``, col ``=`` ``"#AED6F1"``)`\
`  `[`segments`](https://rdrr.io/r/graphics/segments.html)`(``rc``$``outer``[``1``]``, ``yy`` ``-`` ``0.14``, ``rc``$``outer``[``2``]``, ``yy`` ``-`` ``0.14``, lwd ``=`` ``1.5``, col ``=`` ``"#145A32"``)`\
`  ``if`` ``(``rc``$``disconnected``)`` ``{`\
`    `[`points`](https://rdrr.io/r/graphics/points.html)`(``rc``$``inner``, `[`rep`](https://rdrr.io/r/base/rep.html)`(``yy`` ``-`` ``0.14``, ``2``)``, pch ``=`` ``19``, col ``=`` ``"#1E8449"``, cex ``=`` ``1.25``)`\
`    ``for`` ``(``g`` ``in`` ``rc``$``certified_gaps``)`` `[`segments`](https://rdrr.io/r/graphics/segments.html)`(``g``[``1``]``, ``yy`` ``-`` ``0.14``, ``g``[``2``]``, ``yy`` ``-`` ``0.14``, lwd ``=`` ``3``, col ``=`` ``"#E6B0AA"``)`\
`  ``}`` ``else`` ``{`\
`    `[`segments`](https://rdrr.io/r/graphics/segments.html)`(``rc``$``inner``[``1``]``, ``yy`` ``-`` ``0.14``, ``rc``$``inner``[``2``]``, ``yy`` ``-`` ``0.14``, lwd ``=`` ``5``, col ``=`` ``"#1E8449"``)`\
`  ``}`\
`  ``ta`` ``<-`` ``rc``$``true_ate`\
`  ``if`` ``(``!`[`all`](https://rdrr.io/r/base/all.html)`(`[`is.na`](https://rdrr.io/r/base/NA.html)`(``ta``)``)``)`` `[`points`](https://rdrr.io/r/graphics/points.html)`(``ta``, `[`rep`](https://rdrr.io/r/base/rep.html)`(``yy`` ``-`` ``0.14``, `[`length`](https://rdrr.io/r/base/length.html)`(``ta``)``)``, pch ``=`` ``8``, col ``=`` ``"#145A32"``, cex ``=`` ``1.1``, lwd ``=`` ``1.6``)`\
`}`\
[`legend`](https://rdrr.io/r/graphics/legend.html)`(``"bottomleft"``,`\
`       legend ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``"Evans 4.2 ATE interval"``, ``"UC inner bracket (witnessed)"``, ``"UC outer bound (certified)"``,`\
`                  ``"Certified gap (no feasible ATE)"``, ``"True / realized ATE"``)``,`\
`       col ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``"#AED6F1"``, ``"#1E8449"``, ``"#145A32"``, ``"#E6B0AA"``, ``"#145A32"``)``,`\
`       lty ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``1``, ``1``, ``1``, ``1``, ``NA``)``, lwd ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``5``, ``5``, ``1.5``, ``3``, ``1.6``)``, pch ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``NA``, ``NA``, ``NA``, ``NA``, ``8``)``,`\
`       bty ``=`` ``"n"``, cex ``=`` ``0.74``)`\
[`box`](https://rdrr.io/r/graphics/box.html)`(``)`

![Left: certified feasibility of each candidate ATE on interior UC draw
\#3. Right: UC ATE brackets (inner: witnessed; outer: certified)
compared with Evans Theorem 4.2
bounds.](characterization_files/figure-html/fig-ate-bounds-1.png)

Left: certified feasibility of each candidate ATE on interior UC draw
\#3. Right: UC ATE brackets (inner: witnessed; outer: certified)
compared with Evans Theorem 4.2 bounds.

\
[`par`](https://rdrr.io/r/graphics/par.html)`(``op``)`

### 6.3 Relation to the Manski and Balke–Pearl Bounds

The binary UC model sits strictly between two classical causal models on
the same variables $`(X, Y, Z)`$ (formalized end-to-end in Lean 4 in
`UCConstraints/ManskiIVComparison.lean`):

- **Merged (Manski) model:** merges $`(U_1, U_2)`$ into a single
  unrestricted latent $`U \to \{X, Y, Z\}`$. It imposes no constraints
  on $`p`$ (`inMergedModel_iff_mem_stdSimplex`), and its sharp ATE
  identified set is Manski’s (1990) no-assumption interval
  ([`uc_manski_ate_bounds()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_manski_ate_bounds.md),
  Lean: `inMergedModelATE_iff_manskiBounds`).
- **Binary IV (Balke–Pearl) model:** removes the edge $`X \to Z`$ from
  UC, so $`Z`$ is determined by $`U_1`$ alone and
  $`Z \perp\!\!\!\perp (Y(0), Y(1))`$. Its observable constraints are
  Pearl’s (1995) instrumental inequalities
  ([`uc_pearl_iv_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_pearl_iv_check.md),
  Lean: `inIVModel_implies_pearlIV`, complete in the binary case by
  Bonet 2001), and its sharp ATE bounds are the 16-term
  Balke–Pearl (1997) bounds
  ([`uc_balke_pearl_bounds()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_balke_pearl_bounds.md),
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
At $`p^*`$, both of Pearl’s instrumental inequalities equal $`9/10 < 1`$
and $`p^* \in \mathcal{M}_{\mathrm{IV}}`$, so no test of the IV model
can reject it at any sample size; the sharp IV (Balke–Pearl) identified
set is $`[11/25, 16/25] = [0.44, 0.64]`$ (`pStar_inIVModelATE_iff`),
strictly excluding the true UC effect $`\delta = 0`$, whereas the exact
UC identified set is the entire Manski interval
$`[-1/5, 4/5] = [-0.20, 0.80]`$ (`pStar_inUCModelATE_iff`). Conversely,
on the interior IV-compatible showcase distribution ($`p(0,y,z) = 1/8`$,
$`p(1,1,0) = 0.3`$, $`p(1,0,1) = 0.2`$), all three intervals are
strictly nested: Balke–Pearl $`[0.0404, 0.0606]`$$`\subsetneq`$ UC
$`\subsetneq`$ Evans $`[-0.25, 0.35]`$$`\subsetneq`$ Manski
$`[-0.45, 0.55]`$.

\
`p_star`` ``<-`` `[`uc_dist`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_dist.md)`(``0.36``, ``0.01``, ``0.09``, ``0.04``, ``0.04``, ``0.09``, ``0.01``, ``0.36``)`\
`p_show`` ``<-`` `[`uc_dist`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_dist.md)`(``0.125``, ``0``, ``0.125``, ``0.3``, ``0.125``, ``0.2``, ``0.125``, ``0``)`\
\
`show_lo`` ``<-`` `[`uc_ate_bracket`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_ate_bracket.md)`(``p_show``, ``"lower"``, gap_tol ``=`` ``5e-3``, max_nodes ``=`` ``1500L``)`\
`show_hi`` ``<-`` `[`uc_ate_bracket`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_ate_bracket.md)`(``p_show``, ``"upper"``, gap_tol ``=`` ``5e-3``, max_nodes ``=`` ``1500L``)`\
\
`tbl_iv`` ``<-`` `[`data.frame`](https://rdrr.io/r/base/data.frame.html)`(`\
`  Distribution ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(``"showcase"``, ``"p* (true ATE = 0)"``)``,`\
`  Manski ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(`\
`    `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"[%.3f, %.3f]"``, `[`uc_manski_ate_bounds`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_manski_ate_bounds.md)`(``p_show``)``$``ate_lo``, `[`uc_manski_ate_bounds`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_manski_ate_bounds.md)`(``p_show``)``$``ate_hi``)``,`\
`    `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"[%.3f, %.3f]"``, `[`uc_manski_ate_bounds`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_manski_ate_bounds.md)`(``p_star``)``$``ate_lo``, `[`uc_manski_ate_bounds`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_manski_ate_bounds.md)`(``p_star``)``$``ate_hi``)`\
`  ``)``,`\
`  Evans ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(`\
`    `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"[%.3f, %.3f]"``, `[`uc_evans_ate_bounds`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_evans_ate_bounds.md)`(``p_show``)``$``ate_lo``, `[`uc_evans_ate_bounds`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_evans_ate_bounds.md)`(``p_show``)``$``ate_hi``)``,`\
`    `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"[%.3f, %.3f]"``, `[`uc_evans_ate_bounds`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_evans_ate_bounds.md)`(``p_star``)``$``ate_lo``, `[`uc_evans_ate_bounds`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_evans_ate_bounds.md)`(``p_star``)``$``ate_hi``)`\
`  ``)``,`\
`  UC_sharp ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(`\
`    `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"lo in [%.4f, %.4f], hi in [%.4f, %.4f]"``, ``show_lo``$``outer``, ``show_lo``$``inner``, ``show_hi``$``inner``, ``show_hi``$``outer``)``,`\
`    ``"[-0.200, 0.800] (exact, Lean)"`\
`  ``)``,`\
`  Balke_Pearl ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(`\
`    `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"[%.4f, %.4f]"``, `[`uc_balke_pearl_bounds`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_balke_pearl_bounds.md)`(``p_show``)``$``ate_lo``, `[`uc_balke_pearl_bounds`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_balke_pearl_bounds.md)`(``p_show``)``$``ate_hi``)``,`\
`    `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"[%.4f, %.4f]"``, `[`uc_balke_pearl_bounds`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_balke_pearl_bounds.md)`(``p_star``)``$``ate_lo``, `[`uc_balke_pearl_bounds`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_balke_pearl_bounds.md)`(``p_star``)``$``ate_hi``)`\
`  ``)``,`\
`  Pearl_IV_max ``=`` `[`c`](https://rdrr.io/r/base/c.html)`(`\
`    `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"%.3f, %.3f"``, `[`uc_pearl_iv_check`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_pearl_iv_check.md)`(``p_show``)``$``values``[``1``]``, `[`uc_pearl_iv_check`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_pearl_iv_check.md)`(``p_show``)``$``values``[``2``]``)``,`\
`    `[`sprintf`](https://rdrr.io/r/base/sprintf.html)`(``"%.3f, %.3f"``, `[`uc_pearl_iv_check`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_pearl_iv_check.md)`(``p_star``)``$``values``[``1``]``, `[`uc_pearl_iv_check`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_pearl_iv_check.md)`(``p_star``)``$``values``[``2``]``)`\
`  ``)`\
`)`\
`knitr``::`[`kable`](https://rdrr.io/pkg/knitr/man/kable.html)`(``tbl_iv``, caption ``=`` ``"ATE bounds across nested models: Manski >= Evans >= UC >= Balke-Pearl (on IV-compatible p), and p* where Balke-Pearl excludes the true UC ATE = 0."``)`

| Distribution | Manski | Evans | UC_sharp | Balke_Pearl | Pearl_IV_max |
|:---|:---|:---|:---|:---|:---|
| showcase | \[-0.450, 0.550\] | \[-0.250, 0.350\] | lo in \[-0.0875, -0.0833\], hi in \[0.1093, 0.1139\] | \[0.0404, 0.0606\] | 0.556, 0.990 |
| p\* (true ATE = 0) | \[-0.200, 0.800\] | \[-0.200, 0.800\] | \[-0.200, 0.800\] (exact, Lean) | \[0.4400, 0.6400\] | 0.900, 0.900 |

ATE bounds across nested models: Manski \>= Evans \>= UC \>= Balke-Pearl
(on IV-compatible p), and p\* where Balke-Pearl excludes the true UC ATE
= 0. {.table}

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
