# UCConstraints: the unrelated confounding model in Lean 4

A Lean 4 formalization of the observable constraints of the **unrelated confounding** (UC)
model of Evans (2012, *Graphical methods for inequality constraints in marginalized DAGs*,
[arXiv:1209.2978](https://arxiv.org/abs/1209.2978), Figure 3):

```
U₁ → X,  U₁ → Z,  U₂ → X,  U₂ → Y,  X → Z,  X → Y,    U₁ ⊥⊥ U₂.
```

Which distributions `p(x, y, z)` can this model produce? Lean proves that the question is
equivalent to the existence of two independent response-type distributions satisfying a
finite family of max-flow cut inequalities (256 of them when `X`, `Y`, `Z` are binary), and
derives from this the consequences listed below. Lean is a proof checker: each theorem has
been verified by machine from its stated hypotheses.

This directory is the Lean half of the repository. The R code in `../r-pkg/` computes the
steps that are not formalized and decides membership for a given distribution.

## Start here

The library is written as a book. Read it on the website (see below), or in the sources in
this order:

1. [`UCConstraints/Guide.lean`](UCConstraints/Guide.lean): the reading guide. It explains the
   model and the picture used throughout: response types are piles of sand, observed cells
   are bins, and a distribution is in the model when the piles can be poured into the bins.
2. The chapters, from [`FiniteProb`](UCConstraints/FiniteProb.lean) to
   [`ManskiIVComparison`](UCConstraints/ManskiIVComparison.lean).
3. [`UCConstraints/Scope.lean`](UCConstraints/Scope.lean): what is proved in Lean and what
   is computed in R.

No knowledge of Lean is needed to follow the prose. The writing conventions are in
[`docs/prose-style.md`](docs/prose-style.md).

## What is proved

All names are in the namespace `UCConstraints`.

| Chapter | Result | Lean |
|---|---|---|
| 2. Response types | For finite observed types (with `X` nonempty), a distribution comes from some UC structural model, with unobserved variables in arbitrary measurable spaces, iff it is `ucForward α β q` for finite response-type distributions `α`, `β` and conditional distributions `q` of `X` | `inUCModel_iff_inUCBilinear` |
| 3. Cut inequalities | Max-flow min-cut for real-valued bipartite transportation problems with capacities | `transport_exists_iff_cuts` |
| | For binary `X` and finite `Y`, `Z`: `p` is UC iff some `α`, `β` satisfy every cut inequality | `binary_UC_iff_cuts` |
| 4. Binary cube | Evans's Theorem 4.2 condition is equivalent to the eight single-cell bounds, and every UC distribution satisfies it | `evansTheorem42_iff_evansSingleCell`, `inUCModel_implies_evansTheorem42` |
| | The Orbit-24 cut, and the cross-ratio law `ab = cd` on the anti-diagonal face (when the four remaining cells are positive) | `uc_orbit24_diag_le`, `antidiag_face_cross_ratio` |
| | `p4050` satisfies Evans's condition but is not UC | `evansTheorem42_incomplete_for_UC` |
| | The UC model is not convex | `ucModel_not_convex` |
| 5. Coordinates | `α`, `β` in terms of interventional marginals `a₀, a₁, b₀, b₁` and couplings `s, t` | `alphaOf_mem_iff`, `betaOf_mem_iff` |
| | Orbit-7 cuts, the polynomial inequality `p₀₀₀ p₁₁₀ ≤ U₁₄₁ U₁₄₃`, and an Orbits-{1, 15, 17} necessary condition | `uc_orbit7_cut141`, `uc_orbit7_cut143`, `uc_k159_poly`, `uc_d175_cuts` |
| | `pK159` and one `(α, β)` satisfy all Orbit-1 and Orbit-24 cuts, yet `pK159` is not UC | `orbit24_incomplete_for_UC` |
| 6. Elimination | One-variable Fourier–Motzkin elimination; `p` is UC iff five unknowns `(a₀, a₁, b₀, b₁, s)` satisfy the `t`-eliminated cuts | `exists_Icc_linear_cuts_iff`, `binary_UC_iff_5d_t_eliminated` |
| | A necessary condition in `(a₀, a₁, b₀, b₁)` from four Orbit-7 cuts | `uc_orbit1_orbit7_4d_necessary` |
| 7. Treatment effect | The same reductions for the average treatment effect | `inUCModelATE_iff_inUCBilinearATE`, `inUCModelATE_iff_4d_t_eliminated`, `inUCModelATE_implies_evans` |
| | For `p4545` the identified set of the effect is `{-4/5, 0}`; Evans's bounds allow `-2/5` | `p4545_ate_iff`, `uc_ate_strictly_tighter_than_evans` |
| 8. Manski & IV | Nesting `IV ⊂ UC ⊂ Merged (Manski)`, sharpness of Manski bounds, Pearl's IV inequalities and all 16 Balke–Pearl bounds | `inMergedModelATE_iff_manskiBounds`, `inIVModelATE_implies_inUCModelATE`, `inIVModel_implies_pearlIV`, `inIVModelATE_implies_balkePearl` |
| | Full-support `pStar` is interior to IV (`[11/25, 16/25]`), yet UC realizes all of `[-1/5, 4/5]` including `0` (Balke–Pearl invalid under UC) | `pStar_inIVModelATE_iff`, `pStar_inUCModelATE_iff`, `balkePearl_invalid_under_UC` |
| 9. Closed-form witness | Sihag–Patra–Pan (arXiv:2612.00261) Lemma 1: the discriminant `R² - 4 p₅ p₈` is nonnegative | `uc_spp_disc_nonneg` |
| | Their Theorem 1: every binary UC distribution satisfies `W ≥ 0` | `uc_spp_witness_nonneg` |
| | The bound is attained at the point mass `p₇ = 1` | `sppW_pointMass` |

The binary cut characterization (chapter 3, `binary_UC_iff_cuts`) is the same statement as
Theorem 2 of Sihag, Patra and Pan ([arXiv:2612.00261](https://arxiv.org/abs/2612.00261)), an
independent, informal derivation: their supply–demand system on `K₄,₄` is the `256` cuts cell
for cell. Their Theorem 1 gives a further closed-form necessary condition, `W ≥ 0`,
formalized in chapter 9. See [`UCConstraints/Guide.lean`](UCConstraints/Guide.lean) for the
full comparison.

## What is not formalized

These steps are computed by the R package `ucbinary` in [`../r-pkg/`](../r-pkg) and are not used by any proof:

- the reduction of the 256 cuts to 204 facets, their 24 symmetry orbits under the order-16
  group of global relabelings, and their 12 classes under the order-64 variable-relabeling group
  (exact facet enumeration with `rcdd`, cross-checked by LP);
- that each of the 104 cuts in the 9 decoupled orbits is free of `s` or of `t` (Lean proves
  the general separation lemmas but does not apply them to those cuts);
- the elimination of `s` for fixed `(a₀, a₁, b₀, b₁)` and the witness search over those
  four marginals. The global search branches over the two response-type simplices. We have
  not derived a concise quantifier-free description of the binary model;
- that Evans's bounds allow every effect in `[-4/5, 0]` for `p4545` (Lean proves `-2/5`).

## Check it yourself

```sh
lake exe cache get
lake build UCConstraints UCConstraints.Test.Smoke
lake env lean UCConstraints/Test/Smoke.lean
```

`lake build` verifies every proof. The last command prints the logical dependencies of 54
main theorems; each should list only `propext`, `Classical.choice` and `Quot.sound`, the
three standard ones. No proof is left unfinished. Lean, Mathlib and Verso are pinned to
`v4.31.0`, with exact revisions in `lake-manifest.json`.

## The website

The website is a [Verso](https://github.com/leanprover/verso) literate book generated from
the Lean sources, with a [doc-gen4](https://github.com/leanprover/doc-gen4) API reference
for the project's modules. With Lean (via `elan`) and Node.js 18 or later:

```sh
./build-web.sh            # or: node scripts/build-web.mjs
node scripts/serve-web.mjs
```

The build rejects unfinished proofs, checks the output of `UCConstraints/Test/Smoke.lean`,
renders the book and the API reference, and writes the site to `_site/`. The server
previews it at `http://127.0.0.1:8000/`; use it rather than opening the files directly, so
that search works. `./build-web.sh --no-api` skips the API reference, which is faster.

Verso includes the goal state after every tactic step. The proofs here manipulate large
sums, so inline these states would make the chapters tens of megabytes each (over 500 MB in
all). The build (`scripts/assemble-web.mjs`) therefore keeps goal states up to 20 kB in the
page. It moves larger ones into gzip-compressed JSON chunks under `_site/goal-states/`
(about 14 MB in all), and `site-assets/navigation.js` fetches a state when the reader first
hovers over or opens its tactic. Every goal state is available, and each chapter page stays
under a few megabytes.

Verso also nests each tactic inside the label of the tactic that encloses it, so long
combinator chains nested over a thousand levels deep. Browsers cap the depth of a parsed
page (Chromium at 512) and re-parent anything deeper, which stopped the page script and
lost the hovers further down. Below 100 enclosing tactics the build leaves Verso's markup
as it is. Deeper down, it moves a tactic's leading child tactic out of the label to just
before it, without changing the source text or dropping any goal state.
`scripts/check-web.mjs` fails the build if a goal state is missing from its chunk or a page
is nested deeper than 400 elements.

### Publishing on GitHub Pages

The book is published as part of the project website, at
<https://sachsmc.github.io/uc-dag/lean/>. The workflow
[`../.github/workflows/pages.yml`](../.github/workflows/pages.yml) runs the same build from
this subdirectory, then `../site/build-pages.mjs` adds the overview page and the R package
site; it runs on pushes to `master` (the default branch) and on pull requests, and uploads
the assembled site as an artifact. To publish it:

1. In the repository settings, set **Pages → Source** to **GitHub Actions**.
2. Either set the repository variable `DEPLOY_PAGES` to `true` to publish on every push to
   `master`, or run the workflow by hand from `master` with **deploy** checked.

All links in the book are relative, so it works at any subpath. The links to the overview
page and the R package site in the top bar assume the book sits one level below the
overview page (`…/lean/`), as `build-pages.mjs` arranges.

The look (colours, fonts, top bar, light / dark / auto control) is shared with the other two
sites and defined in `../site/theme/`; `scripts/assemble-web.mjs` merges it with the
book-specific styles in `site-assets/`. See [`../site/README.md`](../site/README.md).

## Layout

| Path | Content |
|---|---|
| `UCConstraints.lean` | Root module; imports every chapter |
| `UCConstraints/Guide.lean`, `Scope.lean` | Reading guide and scope (prose only) |
| `UCConstraints/*.lean` | The nine chapters |
| `UCConstraints/Test/Smoke.lean` | `#print axioms` for the main theorems |
| `literate.toml` | Verso configuration: chapter titles, order, landing page |
| `build-web.sh`, `scripts/` | Website build, assembly, link check and preview server |
| `site-assets/` | Top bar and book-specific styles; the shared theme is in `../site/theme/` |
| `docs/prose-style.md` | Writing guide for the prose in the Lean files |
