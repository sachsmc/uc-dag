# The unrelated confounding model

Lead the paper or talk with two Lean results. The law `p4545` has exactly two ATE values, $-0.8$ and $0$. The full-support law `pStar` fits both binary IV and UC, while the two models give different identified sets. The transport formulation explains how the graph produces these restrictions. Include the cut inventory and exploratory history in an appendix.

1. Intro: what is the UC model and how can we characterize its observable margin and causal effects?
2. Why is it challenging? I.e., nonconvex and nonlinear. 
3. What did we do? 
  - The initial attempt (`uc-dag-v1`, with Claude Opus 5.5) explored parametric elimination, unions of polytopes, and ATE comparisons. We have not derived a concise quantifier-free description of the binary model or a closed-form formula for its ATE identified sets. See [Lean scope](../lean/UCConstraints/Scope.lean).
  - In `uc-dag-hermes` (with help from Gemini 4 Hydrogen), we instead formalized the exact existentially quantified equivalences in Lean 4 (response-type bilinear reduction, all 256 Hall cuts, interventional–coupling reparameterization, and exact `t`-elimination), computed the 204-facet / 24-orbit / 104-decoupled cut structure in R (`rcdd`), and built a certified per-dataset branch-and-bound solver (`ucbinary`) for membership and ATE bounds.
  - Went through several rounds of independent review, Opus 5.5, Gemini 4 Neon, and Gemini 4 Hydrogen. 
  - Manual review and attempt at understanding the results
4. Results
  - The bilinear factorization relating the joint distribution to the latent distributions (proved in Lean 4: `inUCModel_iff_inUCBilinear`). 
  - The reduction using Hall's marriage theorem aka min cut max flow. This states that the model is equivalent to all 256 bilinear cut inequalities (proved in Lean 4: `binary_UC_iff_cuts`). 
  - Interventional reparameterization in terms of the 4 marginal causal effects and their couplings (proved in Lean 4: `alphaOf_mem_iff`, `betaOf_mem_iff`). 
  - Elimination of one of the couplings algebraically (`t`-elimination proved in Lean 4: `binary_UC_iff_5d_t_eliminated`; `s`-elimination computed in R).
  - Symmetries and orbits defined by label swapping operations (24 orbits under the order-16 group of global relabelings, 12 classes of the 204 facets under the order-64 variable-relabeling group, computed in R with `rcdd`).
  - Reduction of the cut inequalities: 256 cuts to 204 minimal facets (32 trivial, 20 redundant) and 104 decoupled cuts across 9 orbits (a union of whole classes; computed in R with `rcdd`, not formalized in Lean).
  - Relation to Sihag, Patra and Pan (2026, arXiv:2612.00261), an independent, informal derivation of the same binary characterization. Their Theorem 2 (the supply–demand / Gale criterion) is the same statement as `binary_UC_iff_cuts` — the $256$ cuts coincide cell for cell; theirs is a paper proof for binary variables, ours is Lean plus the general reduction `inUCModel_iff_inUCBilinear`. Twenty of their $224$ non-trivial inequalities are redundant, so the irredundant system is our $204$ facets, and their class `C30o` is Evans (2012) Theorem 4.2 (Orbit 1); their order-$64$ variable-relabeling group preserves the response-type product structure. Their Theorem 1 gives a closed-form necessary condition `W ≥ 0`, implemented as `uc_spp_witness_check()` and formalized in Lean as `uc_spp_witness_nonneg` (`lean/UCConstraints/BinaryCubeWitness.lean`); it is not a complete characterization (neither work gives a quantifier-free description of the model).
  - Deciding membership via spatial branch-and-bound: with `exact = TRUE`, `non_member` is certified rigorously in exact rational arithmetic (for boxes above floating-point `tol_prune`), while `member` is witnessed in floating point by a realization within L1 tolerance `tol_member` (default `1e-10`), unless `require_exact_witness = TRUE` asks for a rational realization. 
  - Some cuts yield symbolic constraints: e.g. Evans' relaxation, the anti-diagonal cross-ratio law, and `uc_k159_poly`. 
  - Bounds on the ATE. 
  - Relation to the Manski and Balke-Pearl bounds: strict nesting $\mathrm{IV} \subsetneq \mathrm{UC} \subsetneq \mathrm{Merged\ (Manski)}$ and the full-support counterexample $p^*$ (interior to the IV model with Pearl inequalities $9/10 < 1$, Balke–Pearl interval $[11/25, 16/25]$, yet UC identified set $[-1/5, 4/5]$ containing the true ATE $= 0$), proved end-to-end in Lean 4 (`lean/UCConstraints/ManskiIVComparison.lean`: `inMergedModelATE_iff_manskiBounds`, `inIVModelATE_implies_balkePearl`, `pStar_inIVModelATE_iff`, `pStar_inUCModelATE_iff`, `balkePearl_invalid_under_UC`) and implemented in `ucbinary` (`uc_manski_ate_bounds()`, `uc_pearl_iv_check()`, `uc_balke_pearl_bounds()`, vignette §6.3). 
  - Confidence sets for the ATE from sampled data: every effect compatible with some distribution in a confidence region for $p$ (`uc_ate_confint()`, vignette `confidence-bounds`). The sets can have gaps, assume a simple random sample, and are conservative. The method follows Song, Guo, Chan and Richardson (arXiv:2405.09510), who treat the IV model.
  - Applications in epidemiology: proxy of an IV easier to find than an IV or complete mediator. Covariate averaging bounds. 
  - Future directions: beyond binary, additional proxies, other nonlinear scenarios. 
  
  
  
