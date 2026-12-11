/-!
# The Unrelated Confounding Model, Formalized

This book is a companion, written in the Lean proof assistant, to a characterization of
the observable constraints of the *unrelated confounding* (UC) model of Evans (2012,
*Graphical methods for inequality constraints in marginalized DAGs*, arXiv:1209.2978,
Figure 3). Every chapter is a Lean source file. The prose sits beside the definitions and
proofs it describes, and the code shown is the code that Lean checks.

## The model

Three observed variables `X`, `Y`, `Z` and two unobserved variables `U₁`, `U₂` are joined by
the edges

* `U₁ → X`, `U₁ → Z`, `U₂ → X`, `U₂ → Y`, `X → Z`, `X → Y`,

and `U₁` is independent of `U₂`. Read `X` as a treatment and `Y`, `Z` as two outcomes. The
treatment is confounded with each outcome, but by two different sources: whatever confounds
`X` and `Z` is unrelated to whatever confounds `X` and `Y`.

The question is: which joint distributions `p(x, y, z)` can such a model produce? Call the
set of them the *UC marginal model*. Because `X` has two independent unobserved parents,
the model has c-degree 2, and the polytope methods that work at c-degree 1 do not apply.
The answer turns out to be neither a polytope nor even a convex set.

## The picture: piles and bins

The whole development rests on one picture, worth having in mind before reading any code.

* **Response types.** Each value of `U₁` fixes how `Z` responds to `X`: a function
  `rZ : x ↦ z`. Each value of `U₂` fixes a function `rY : x ↦ y`. These are the *response
  types*. Their distributions are `α` (for `rZ`) and `β` (for `rY`), and since `U₁` and `U₂`
  are independent, the pair `(rZ, rY)` has the product distribution `α(rZ) · β(rY)`.
* **Piles.** Think of each pair `(rZ, rY)` as a pile of sand of mass `α(rZ) · β(rY)`.
* **Bins.** Think of each observed cell `(x, y, z)` as a bin that must end up holding exactly
  `p(x, y, z)`.
* **Pouring.** The treatment `X` may depend on both `U₁` and `U₂` in any way, so it may split
  each pile however it likes. The part of pile `(rZ, rY)` sent to treatment `x` lands in the
  bin `(x, rY(x), rZ(x))`. When `X` is binary, every pile has exactly two bins it can reach:
  `(0, rY(0), rZ(0))` and `(1, rY(1), rZ(1))`.

So a distribution `p` is in the UC model exactly when there are pile sizes `α`, `β` that can
be poured into the bins to fill each one exactly. For fixed `α` and `β` this is a
transportation problem, and the max-flow min-cut theorem (in Hall's form) answers it: the
pouring is possible exactly when, **for every set of bins, the piles trapped in that set,
which can reach no bin outside it, weigh no more than the set holds.** With binary `X`, a
set of bins is a pair `(E₀, E₁)` of sets of `(y, z)` cells, one for each arm `X = 0` and
`X = 1` (these are sets of observed cells, not the unobserved `U₁`, `U₂`). When `Y` and `Z` are binary as well, there are `16 × 16 = 256` such pairs, so
`256` *cut inequalities*.

Everything else follows from this picture.

* **Evans's Theorem 4.2 sees one arm at a time.** Its conditions are the eight cuts that
  constrain a single cell: `p(ξ, y, z) ≤ P(Z(ξ) = z) · P(Y(ξ) = y)`. Each involves only one
  treatment arm `ξ`. A cut whose bins lie in both arms traps piles through the way a single
  response type behaves under *both* treatments, and Evans's condition cannot see it.
* **The cross-ratio law.** If all four cells with `y = z` are empty, then no pile whose two
  bins both have `y = z` may have any mass. Those are the piles with `rY = rZ`. When the
  other four cells are positive, this forces the product of the two `X = 0` cells to equal
  the product of the two `X = 1` cells: `a · b = c · d`.
* **Non-convexity.** A curved equation cannot cut out a convex set. Mixing two UC populations
  is like adding a hidden coin that affects both `Y` and `Z`, which links `U₁` and `U₂`, and
  that is what the model forbids.
* **Symmetry orbits.** Flipping the labels of `X`, `Y` or `Z`, or swapping the roles of `Y` and
  `Z`, permutes the cuts. Cuts in one orbit of this symmetry group are the same inequality in
  different coordinates, so the orbits (numbered 1 to 24) organize the discussion.

## Reading order

1. **Finite probability** (`UCConstraints.FiniteProb`): distributions on finite sets as points
   of the probability simplex, and the product constructions used later.
2. **From structural models to response types** (`UCConstraints.BilinearReduction`): for any
   finite observed variables `(X, Y, Z)` with `X` nonempty, any UC model—with unobserved
   variables in arbitrary measurable spaces—is equivalent to the finite description
   `p = ucForward α β q` (`inUCModel_iff_inUCBilinear`).
3. **Piles and bins: the cut inequalities** (`UCConstraints.BinaryCuts`): a real-valued
   max-flow min-cut theorem (`transport_exists_iff_cuts`), and its consequence for binary
   `X`: membership holds exactly when some `α`, `β` satisfy every cut
   (`binary_UC_iff_cuts`).
4. **The binary cube** (`UCConstraints.BinaryCube`): Evans's Theorem 4.2 is equivalent to the
   eight single-cell bounds, the cross-ratio law on the anti-diagonal face, a distribution
   that passes Evans's test but is not UC, and non-convexity.
5. **Coordinates and the Orbit-7 cuts** (`UCConstraints.BinaryCubeAlgebraic`): rewriting
   `α`, `β` through the interventional marginals `a₀, a₁, b₀, b₁` and the couplings `s, t`, a
   polynomial inequality in `p` alone (`uc_k159_poly`), and a distribution that passes the
   Orbit-1 and Orbit-24 cuts but is not UC.
6. **Eliminating a coupling** (`UCConstraints.BinaryCubeElimination`): Fourier–Motzkin
   elimination removes `t` exactly, leaving a characterization in five real unknowns
   (`binary_UC_iff_5d_t_eliminated`).
7. **The average treatment effect** (`UCConstraints.BinaryCubeATE`): the same reduction for
   the set of treatment effects compatible with `p`, and an example where that set is two
   points.
8. **Manski and Balke–Pearl bounds** (`UCConstraints.ManskiIVComparison`): the nesting
   `IV ⊂ UC ⊂ Merged (Manski)`, Pearl's instrumental inequalities and the Balke–Pearl
   bounds for IV, and a full-support distribution interior to the IV model where the
   Balke–Pearl interval excludes the true UC effect.
9. **A closed-form witness** (`UCConstraints.BinaryCubeWitness`): the inequality of Sihag,
   Patra and Pan (2026), a single closed-form necessary condition, `W ≥ 0`
   (`uc_spp_witness_nonneg`), with the discriminant condition that makes it real
   (`uc_spp_disc_nonneg`) and the point mass at `p₇ = 1` where the bound is attained.

The chapter `UCConstraints.Scope` says what is proved in Lean and what is computed by the R
code in `r-pkg/`. In short: Lean proves the exact reductions and the examples. The facet
enumeration of the 256 cuts, the 24 orbits and the 12 classes of the order-64 variable-relabeling
group, the separation of the 104 decoupled cuts and the final search over `(a₀, a₁, b₀, b₁)`
are computed in R.

## Relation to Sihag, Patra and Pan (2026)

Sihag, Patra and Pan (arXiv:2612.00261) give an independent, informal derivation of the same
binary characterization. Their Theorem 2 — that classicality is equivalent to the existence
of response-type distributions satisfying the supply–demand (Gale) inequalities — is the same
statement as `binary_UC_iff_cuts`: their supply–demand system on `K₄,₄` is the `256` cuts cell for cell.
They prove it on paper for binary variables; here it is proved in Lean, together with the
general reduction `inUCModel_iff_inUCBilinear`. They group the `224` non-trivial inequalities
into `15` symmetry classes; `20` of those inequalities are redundant, so the irredundant
system is the `204` facets of the R code, and their class `C30o` is Evans's Theorem 4.2
(Orbit 1). Their Theorem 1 gives a further closed-form necessary condition, `W ≥ 0`, which is
formalized in `UCConstraints.BinaryCubeWitness` (`uc_spp_witness_nonneg`). It is necessary,
not complete: neither work gives a quantifier-free description of the model.

## How to read a Lean statement

A theorem's statement is its complete content; every assumption is written in it. A few
conventions recur.

* A distribution on a finite type `α` is a function `p : α → ℝ` with `p ∈ stdSimplex ℝ α`,
  meaning its entries are nonnegative and sum to `1`.
* `Bool` stands for a binary variable; `false` is the value `0` and `true` is `1`. A cell is
  written `p (x, y, z)`, so `p (false, true, false)` is `p(X = 0, Y = 1, Z = 0)`.
* A response type for `Z` given binary `X` is a function `Bool → Bool`; `mkRespZ z₀ z₁` is the
  one with `Z(0) = z₀` and `Z(1) = z₁`, and similarly `mkRespY`.
* `A ↔ B` means "`A` if and only if `B`", `∃ x, …` means "there is an `x` such that …", and
  `Finset` is a finite set.

The R code orders the eight cells with `x` fastest, then `y`, then `z`. So the R vector
`(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0)` is the Lean distribution `p4050`, with
`p(0,1,0) = 2/5`, `p(1,1,0) = 1/20`, `p(0,0,1) = 1/20` and `p(1,0,1) = 1/2`.

## Verification

All results are proved without unfinished proofs, and depend only on Lean's three standard
logical principles: `propext`, `Classical.choice` and `Quot.sound`. The file
`UCConstraints/Test/Smoke.lean` prints these dependencies for the main theorems; the website
build checks its output.
-/
