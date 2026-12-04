# Response to the academic and software review

**Date** 4 December 2026  
**Review** [Academic and software review of uc-dag-hermes](repository-review-2026-12-04.md)

## 1. Numerical correctness and the ATE API

- Evans’s test recomputes small discriminants in rational arithmetic and checks proposed interval exclusions by comparing isolated radicals. The Sihag–Patra–Pan check confirms proposed violations by an exact sign comparison. The k159 and cross-ratio checks also confirm proposed violations rationally. The cross-ratio check requires the theorem’s exact support condition. A supplied rational law is preserved through the fast checks.
- Exact ATE queries recover a rational realization by fixing one response-type distribution and solving for the other distribution and the transport plan in rational arithmetic. A nearby numerical witness remains available as an approximation. An exact endpoint and a separately verified outer bound are required for an exact-mode completion flag.
- `uc_ate_bounds()` reports disconnectedness only when an independently verified rational gap lies strictly between two rational witnesses for the same law. Numerical gap candidates and exact exclusions have separate fields. Exact mode requires rational attainment at the membership stage. The numerical Evans estimates no longer control exact ATE preflight.
- Figure 4.1 states the positivity condition for the anti-diagonal curve, supplies a rank-one sufficiency proof, and shows the compatible edge counterexample. The second panel shows individual tested tables.

## 2. Scope, related work, and examples

- The overview and dissemination outline lead with the exact two-point ATE set and the observed-law equivalence in the IV/UC counterexample. The characterization distinguishes the finite-alphabet response-type theorem from the cut theorem for binary treatment, and identifies the 204 facets as mixed facets of the lifted transport polytope. The order-64 group is described as variable relabelings that preserve the response-type product.
- The related work now covers general discrete polynomial bounds, inflation, the c-degree-one result, and Lauand et al. The comparison with Sihag, Patra, and Pan labels the observed agreement near the quantum threshold as numerical evidence. It cites the revised Lauand preprint for the penalized bound.
- The characterization includes a full-support example. Applying independent outcome flips with probability `1/10000` to both realizations of `p4545` gives the same positive law and attainable effects `-0.79984` and `0`. The rational solver excludes `[-3/5,-1/5]`, and the proof replays. The continuity and compactness argument explains persistence at sufficiently small positive flip probabilities.
- [The exact face baseline](exact-face-baseline.R) compares independent rational cross-ratio membership against rational branch-and-bound on three positive anti-diagonal tables under a 250-box, five-second search budget. The branch-and-bound agreed on the member and the separated nonmember. It returned `unknown` for the much closer nonmember. The comparison is specific to this face.

## 3. Software, reproducibility, and checks

- The `evidence` field identifies the guarantee of each result. A rational branch-and-bound refutation can retain its exact target, effect range, stable cut IDs, and a box partition with replayable exclusions. `uc_check_proof()` recomputes the exclusions in rational arithmetic and verifies that the tree covers the root.
- Cut, orbit, and class IDs derive from canonical subset pairs. The original row and orbit numbers remain available. Enumeration checks the exact facet set before assigning those numbers.
- The ATE and membership workflows pass remaining time to nested searches and bound each search’s box expansions. A single native solver call can finish after the deadline.
- The independent Python membership checker reconstructs a valid floating-point transport plan before using its residual to accept a witness. Historical reference files retain their provenance.
- The R package check runs in a dedicated workflow. Pages consumes the pkgdown artifact built and link-checked from the same source revision. The benchmark script records component provenance, stages, settings, and solver versions and supports parallel workers on Unix.
- New live tests cover cancellation, vanishing probabilities, relabeling, exact ATE attainment, a perturbed nonmember, proof replay and tampering, the full-support gap, budgets, and stable cut identifiers.

## 4. Reporting

The vignettes now describe population-law calculations and sampling uncertainty. Figure labels distinguish numerical witnesses, enclosing estimates, and excluded intervals. The benchmark reports the random-draw denominator separately from the two constructed cases, labels the full pipeline as the reference classification, and gives false rejections and unresolved counts by validation-set provenance. The documentation gives the dimensions of each formulation and identifies which search uses each one.

## Verification

- `lake build UCConstraints UCConstraints.Test.Smoke` and the separate smoke audit passed. All 54 audited declarations used only `propext`, `Classical.choice` and `Quot.sound`.
- The full R suite passed all 881 live assertions, with the opt-in cached suite handled separately. A clean package build with both vignettes and `R CMD check --no-manual` finished with `Status: OK`.
- The independent facet and SPP checks confirmed all 204 lifted facets, 24 global-label orbits, and 12 classes under the order-64 group. The updated Python checker agreed on the separated examples and returned `unknown` for `g74` at 5,000 nodes. The R rational path still refuted `g74`. The independent Python ATE check recovered the two numerical extrema for `p4545`.
- Direct rational enumeration reproduced both full-support witnesses. The solver expanded 35 boxes to exclude `[-3/5,-1/5]`, and replay verified the exclusion. An exact Evans-cut relaxation refutation also replayed after nine expansions.
- The Lean book and API reference passed their local link checks. Node subprocess creation was restricted locally, so Pandoc was invoked directly before checking the staged Pages assembly. The offline pkgdown build used cached dependencies and skipped its optional registry lookup.
- The full benchmark was recomputed. It found 30 refutations among 643 Evans-passing random tables plus two hand-built cases. Rational branch-and-bound verified all 61 selected refutations across the benchmark and slices. The 126-cut relaxation refuted 29 of 32 benchmark gaps. The refreshed run recorded `spp_w` for `g664`, `bnb_exact` for `g74`, and zero `non_member` or `unknown` outcomes in each of the five validation sets. The cache includes per-component source fingerprints and solver settings.

The refreshed cache passed all 35 reference-regression assertions.
The rebuilt pkgdown site passed checks across 35 HTML files and 1,009 internal links. The complete staged website also passed its local link check. The pkgdown workflow pins the Pandoc version used for published Markdown. The local offline build separately enabled inline TeX conversion with the available Pandoc version. [setup-pandoc inputs](https://github.com/r-lib/actions/tree/v2/setup-pandoc)

## Follow-up

A second check of these changes, before they were committed, led to the following additions.

- Exact mode warns once per session when `p` is a double vector. Exact arithmetic reads the binary64 values as the law, so a rounded decimal can lie just outside the model. The decimal law `c(0, 0, .45, .15, .1, .3, 0, 0)` lies on the cross-ratio curve, but its double rounding does not. A `gmp::bigq` vector specifies a decimal law exactly.
- The pkgdown site is built with Pandoc 3.13, the version pinned in CI. The committed Markdown keeps its MathJax delimiters. This replaces the offline build described above. The link check covered 35 HTML files and 1,012 internal links.
- The benchmark cache is recomputed from the committed code (`1e4cfb6`). Every component records that revision and source fingerprints that match it, and the verdicts match the earlier run. The manifest also records whether the fingerprinted sources differ from the recorded revision.
- The section references in the README and the characterization vignette are fixed. The documentation calls the order-64 group the variable-relabeling group throughout. The dissemination outline describes `require_exact_witness`.
- The full R suite passed all 888 live assertions, including a test of the warning. `R CMD check --no-manual` finished with `Status: OK`.
