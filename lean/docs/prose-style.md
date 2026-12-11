# Writing guide for prose in this library

Use this guide when writing module documentation (`/-! … -/`) and docstrings (`/-- … -/`)
in the Lean sources. The website renders both as the text of the book.

The readers are statisticians and causal inference researchers who know the unrelated
confounding problem but not Lean. A reader should be able to tell, from the prose alone,
what a chapter establishes, why it is true, and where it sits in the reduction from
structural models to the R decision procedure.

## The picture

The book explains the mathematics with one picture, introduced in the reading guide
(`UCConstraints/Guide.lean`). Use its words consistently.

- **Response type**: the function `rZ : x ↦ z` (or `rY : x ↦ y`) fixed by a value of `U₁`
  (or `U₂`). Distributions `α` and `β`.
- **Pile**: a pair `(rZ, rY)`, of mass `α(rZ) · β(rY)`.
- **Bin**: an observed cell `(x, y, z)`, which must hold `p(x, y, z)`.
- **Pouring**: the conditional distribution `q` of `X` given the pile; the part sent to
  treatment `x` lands in the bin `(x, rY(x), rZ(x))`.
- **Trapped**: a pile is trapped in a set of bins when every bin it can reach is in the set.
  A cut inequality says the piles trapped in a set weigh no more than the set holds.
- **Arm**: the cells with a given value of `X`.

Do not introduce other metaphors. Outside this picture, say what is shown.

## Plain statements

Say what is true, in the present tense. Do not narrate how the development grew: avoid
"now", "previously", "newly", "no longer", "not yet", "will be".

Avoid filler intensifiers unless they carry meaning: "exact", "explicit", "strict",
"genuine", "precisely", "closed-form", "cleanly". "Exact rational arithmetic" is fine; an
"exact equivalence" is an equivalence. Avoid bold claims in docstrings; the statement shows
the strength of the result.

A module doc has a title, a few paragraphs on what the chapter proves and the idea behind
it, and a short list of results. Section docs (`/-! ## … -/`) explain the idea of the next
group of declarations. A docstring is usually one or two sentences stating the result in
words. Do not restate the signature when it adds nothing, and do not add docstrings to
minor helper lemmas.

## Accuracy

Prose is checked against the signature. Never claim more than the Lean statement says.

- Keep apart what Lean proves and what R computes. The facet reduction from 256 to 204 cuts,
  the 24 orbits and the 12 classes of the order-64 variable-relabeling group, the separation of
  the 104 decoupled cuts, the elimination of `s` and the final search over `(a₀, a₁, b₀, b₁)`
  are computed in R. Say so whenever they come up, and point to `UCConstraints.Scope`.
- Cut and orbit numbers (`cut 141`, `Orbit 7`) are the R package's (`uc_build_cuts()` in
  `r-pkg/R/cuts.R`). Every Lean statement names its cut by the cell sets `E₀` and `E₁` (one per arm of `X`).
  Never call them `U₀`, `U₁`: `U₁` and `U₂` are the unobserved variables of the graph.
- A result for one pair `(α, β)` is not a result for all pairs. A necessary condition is not
  a characterization.

## Notation

- Cells are `p(x, y, z)`, with `0` for `false` and `1` for `true`. In Lean,
  `p (false, true, false)` is `p(0, 1, 0)`.
- The R package orders the eight cells with `x` fastest, then `y`, then `z`. Give an R
  vector only together with the cells it means.
- Interventional marginals `a₀ = P(Z(0) = 0)`, `a₁ = P(Z(1) = 0)`, `b₀ = P(Y(0) = 0)`,
  `b₁ = P(Y(1) = 0)`; couplings `s = P(Z(0) = 0, Z(1) = 0)` and `t = P(Y(0) = 0, Y(1) = 0)`.
- Refer to Evans (2012), Theorem 4.2, as "Evans's condition" once it is introduced, and
  to the eight inequalities equivalent to it as "the single-cell bounds".

## Words the build rejects

The build scans every `.lean` file, comments included, and fails on the whole words
`sorry`, `admit` and `axiom`. Do not use them in prose. Write "unfinished proof", "logical
principle" or "assumption" instead.

## Formatting

Verso renders module docs and docstrings as Markdown. Use headings, short paragraphs,
bullet lists and backticks. Do not use tables or raw HTML inside Lean files. Write
mathematics in Unicode inside backticks (`α(rZ) · β(rY)`), not LaTeX. Wrap lines at about
90 characters, as the surrounding files do.
