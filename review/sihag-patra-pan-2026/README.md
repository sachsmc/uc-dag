# Comparison with Sihag, Patra and Pan (2026)

S. Sihag, P. Patra and A. K. Pan, *Full characterization of classicality in minimal no-input causal network: A noise-robust witness*, arXiv:2612.00261v1 (30 Nov 2026). Abbreviated below as **SPP**. Every claim below that is marked *verified* was checked by a script in this directory; outputs are in `outputs/`.

## Summary

| SPP result | Relation to this repository | Status |
|---|---|---|
| Thm 2: classical iff ∃ α, β such that the 224 supply–demand (Gale) inequalities hold | The same statement as `binary_UC_iff_cuts` (Lean). The 256 inequalities are identical, cell for cell. | Verified (`s1`) |
| "224 inequalities in 15 symmetry classes" | Correct as stated, but 3 of the 15 classes (C30k, C30m, C30n; 20 inequalities) are redundant: they are sums of Evans single-cell bounds. The irredundant system is our 204 facets in **12** classes. | Verified (`s1`) |
| 15 classes under relabelings | Their group (order 64) is larger than the one in `uc_symmetries()` (order 16). Our 24 orbits merge into their 12 facet classes. | Verified (`s1`) |
| Reduction to "six free variables" | The same dimension as our `(a₀, a₁, b₀, b₁, s, t)`. SPP stop at the existential statement; the repository goes on to eliminate `t`, then `s`, and gives a certified decision procedure. | — |
| Lemma 1: `√p(a₊,b₋,c₊) + √p(a₋,b₋,c₋) ≤ 1` | Implied by Evans 4.2 (`EvansSingleCell`). It is exactly the discriminant part of `uc_evans_bounds()`; Evans 4.2 is strictly stronger. | Verified (`s5`) |
| Thm 1: the nonlinear witness `W ≥ 0` | **New relative to this repository.** It is a closed-form, quantifier-free necessary condition. Their proof is correct (checked line by line, and their 4 × 60 model is exactly the set of valid strategies). It complements our certificates: it catches points that Evans, k159 and the cross-ratio law all miss. | Verified (`s2`, `s3`) |
| W certifies nonclassicality for θ ∈ (0°, 39.71°); classical on [39.71°, 45°] | Our oracle agrees on both sides. SPP's own evidence leaves a gap: W = 0 at 39.70961°, but their explicit classical strategy (D1) is valid only from 39.71044°. Our oracle finds witnesses throughout the gap (down to 39.70962°), so W is tight on this family to within 10⁻⁵ degrees. | Verified (`s3`, `s4`, `s7`) |
| The I′ ≤ 2.562 bound of Lauand et al. is wrong; the correct bound is 2.603 | Their counterexample D2 is a UC member (our oracle and their explicit strategy). But Lauand et al. had already revised it: arXiv:2404.12790**v2** (12 Oct 2026) states C_I′ = 11/6 + 4√3/9 ≈ 2.60313. The 2.562 bound appears in v1 for the penalized inequality. | Verified (`s3`), source check |

## 1. Notation

SPP's Bob is our `X`, Alice is `Z` and Charlie is `Y`. We map b₊ → x = 0, a₊ → z = 0 and c₊ → y = 0. Their `p₁ … p₈` (Eq. C8) map to `uc_idx(x, y, z)`. Their response blocks α₁, α₂, α₃, α₄ are our types `(Z(0), Z(1)) = (0,0), (0,1), (1,0), (1,1)`, i.e. ids `1, 3, 2, 4`, and likewise for β. In this map their Table II gives a bijection from the 16 edges of K₄,₄ onto the 16 cells of `α βᵀ` (`s1`).

The classical model (their Eq. 4) is the UC model of this repository, `U₁ → X, Z; U₂ → X, Y; X → Y, Z`. SPP do not cite Evans (2012), where the model and its Theorem 4.2 bound first appear.

## 2. Theorem 2 versus `binary_UC_iff_cuts`

**Same inequalities.** Building their 256 inequalities from Table II alone gives exactly the 256 Hall cuts that `uc_build_cuts()` matches its facets against.
- 32 are trivial (31 with an empty side, plus the full–full cut).
- All 204 of our facets are among the remaining 224.
- The other **20 are redundant**.

**Classes and redundancy.** The order-64 group has 15 orbits on the 224 inequalities. These are exactly SPP's 15 classes: each printed representative C30a–C30o has the right left-hand side and lies in a different orbit. Every orbit is either all facets or all redundant:

| SPP class | E₊, E₋ (representative) | Size | Facets | ucbinary orbits |
|---|---|---|---|---|
| C30a | {p1}, {p5} | 16 | 16 | 14, 19, 21 |
| C30b | {p1,p2}, {p5} | 32 | 32 | 15, 16 |
| C30c | {p2,p3}, {p5} | 16 | 16 | 12, 20 |
| C30d | {p1,p2,p3}, {p5} | 32 | 32 | 13, 17, 18 |
| C30f | {p1,p2}, {p5,p6} | 8 | 8 | 11, 23 |
| C30g | {p1,p3}, {p5,p6} | 8 | 8 | 10 |
| C30e | {p2,p3}, {p5,p6} | 16 | 16 | 7 |
| C30i | {p1,p2,p3}, {p5,p6} | 32 | 32 | 5, 9 |
| C30h | {p2,p3}, {p6,p7} | 4 | 4 | 6, 24 |
| C30j | {p1,p2,p3}, {p6,p7} | 16 | 16 | 3, 8 |
| C30l | {p1,p2,p3}, {p5,p6,p7} | 16 | 16 | 2, 4, 22 |
| C30o | P₊, {p5,p6,p7} | 8 | 8 | 1 (Evans 4.2) |
| C30k | P₊, {p5} | 8 | **0** | — |
| C30m | P₊, {p5,p6} | 8 | **0** | — |
| C30n | P₊, {p6,p7} | 4 | **0** | — |

Representatives are as printed in SPP (C30a–C30o). `s1` prints a different representative for some orbits, e.g. with P₊ and P₋ exchanged; it checks that each printed representative falls in a distinct orbit.

**Why the three classes are redundant.** C30o is Evans's single-cell bound `p(x,y,z) ≤ P(Z(x)=z) P(Y(x)=y)`: our Orbit 1, `EvansSingleCell`. Take a cut in which one side is the whole of P₊; let S be the complement, within P₋, of the other side. In complement form, the cut says that the cells touching S carry at least the mass of S. Each cell touches exactly one vertex of P₋, so that cell mass is `Σ_{(y,z)∈S} P(Z(1)=z) P(Y(1)=y)`, and the cut is the sum of the single-cell bounds over S. The same holds with P₊ and P₋ exchanged. For |S| = 1 it is C30o itself. For |S| = 2, 3 it gives C30k, C30m and C30n. SPP do not notice the redundancy, and do not recognise C30o as Evans's inequality.

**Symmetry group.** The full relabeling group is generated by six moves:
- flip `Y` in one arm only (`Y(0)` or `Y(1)`);
- flip `Z` in one arm only;
- flip `X`;
- swap `Y ↔ Z`.

It has order 64. `s1` checks that it is a group (64 distinct elements, closed under composition). It also checks that it preserves both the 256-cut set and the 204-facet set, and that it maps UC distributions to UC distributions (witnesses transported). `uc_symmetries()` uses only global flips, a subgroup of order 16, so its 24 orbits are finer than necessary. Under the full group:
- The 104 decoupled cuts are a union of full orbits (the classes of C30b, C30e, C30f, C30g, C30i, C30o). This holds even though the per-arm flips act on `s` and `t` affinely (e.g. `s ↦ a₁ − s`), which changes the value of `D0`.
- The 126-cut relaxation is **not** invariant. It contains ucbinary orbits 24, 17, 14 and 21, but not their partners 6, 13, 18 and 19 in the same full orbits.

**Proofs.** SPP prove sufficiency by a minimum-gap / augmenting-path argument (Prop. 1, Lemma 3). I checked it and it is sound: it is the standard max-flow/min-cut proof of Gale's theorem, specialised to K₄,₄. This repository has:
- `transport_exists_iff_cuts`, a Lean proof of the general transport/cut theorem for arbitrary finite index sets;
- `inUCModel_iff_inUCBilinear`, which derives the finite bilinear form from a measurable SCM with arbitrary latent spaces and finite observed alphabets.

SPP instead assume deterministic responses on finite partitions "without loss of generality" (Fine's argument) and treat only the binary case.

**After the six variables.** SPP end with "determine whether six free variables satisfy 224 inequalities". They give no algorithm and no further structure. The repository continues from the same six-dimensional form:
- interventional coordinates (`alphaOf`, `betaOf`);
- the decoupled orbits;
- Fourier–Motzkin elimination of `t` (`binary_UC_iff_5d_t_eliminated`);
- exact elimination of `s` for fixed marginals;
- a certified spatial branch-and-bound;
- ATE bounds.

Neither work gives a quantifier-free description of the model.

## 3. Theorem 1: the witness W

`W = 2M(R + D − 2p(a₋,b₋,c₊) − 2m) + G²`, with `R, D, M, m, G` as in SPP Eq. (7), applied to all 64 relabelings of `p`. Write `W_min` for the minimum over the relabelings.

**Proof check.** The proof uses SPP's 4 × 60 deterministic model (Eq. A31). `s3` checks that model:
- Every pair (α_i, β_j) lands in exactly one cell.
- The 60 β-strategies are distinct.
- They are exactly the 60 valid (Bob, Charlie) deterministic strategies.

There is one typo: Eq. (A21) defines β₇ with β₂,₁, which would make it empty. It should be β₂,₀, as in (A17), and that is how A31 uses it. I then checked every step of Lemma 2 and the final chain (B26)–(B32) against the index sets, including the set identities `U₀+U₁+U₂ = V₀+V₁+V₂ = T₀+T₁ = S₁`, `U₀ ⊆ T₀`, `V₀ ⊆ T₁` and the containments in (a) and (b). The proof is correct. It is elementary (Cauchy–Schwarz plus bookkeeping), so a Lean formalization on top of the deterministic form is feasible.

**Numerical validity** (`s2`): there is no violation of `W_min ≥ 0` on any of these:

| Test set | Size | Smallest `W_min` |
|---|---|---|
| Reference members | 619 | 1.4 × 10⁻⁹ |
| Near-boundary members | 26 | 0.0022 |
| `uc_sample_true` draws, Dirichlet shapes 0.05–5 | 4 × 5000 | ≥ 0 |
| Deterministic-kernel draws | 20000 | −2 × 10⁻¹⁸ (rounding) |

A multistart search over the UC parameterization (300 starts) finds a minimum of 1.2 × 10⁻¹⁴: the bound is attained, not violated.

**Detection power** (`s2`, `s5`, `s6`):
- **Hard reference non-members** (33 certified non-members, all Evans-passing): W catches 1 (g664). k159 catches 5 with 16 relabelings and 7 with 64. The cross-ratio law catches 1 with 16 and 2 with 64. All closed-form certificates together catch 9 of 33.
- **Random distributions** (20000 Dirichlet(0.3) draws): W ∪ Evans rejects 34 more points than Evans alone. k159 rejects **none** of these 34. Four of them were certified `non_member` by `uc_membership_check()`.
- **The quantum family** (ϕ₁ = ϕ₂ = 45°, χ = 0): every point satisfies Evans 4.2 and k159. It lies exactly on the surface F = 1, the boundary of the discriminant part of Evans 4.2. W certifies nonclassicality for all θ ∈ (0°, 39.7096°).
- **Speed.** At θ = 39.5° our full certified procedure returns `unknown` after 205 s with the default budget; W decides it in microseconds.

**Lemma 1 against Evans 4.2.** `(1 + p₀₀ − p₁₁)² − 4p₀₀ ≥ 0 ⟺ √p₀₀ + √p₁₁ ≤ 1` (for `p₀₀ + p₁₁ ≤ 1`). So F ≤ 1 over all relabelings is exactly the pair of discriminant conditions in `uc_evans_bounds()`. On the Dirichlet sample, F ≤ 1 holds but Evans fails for 271 points, and the converse never happens. Lemma 1 is strictly weaker than Evans 4.2.

## 4. The maximally entangled family

`s3` recomputes `p_Q` from Eqs. (10)–(13), independently of SPP's closed form. It agrees with their Eq. (14) to 2 × 10⁻¹⁶ at 50 random angle settings.

| θ (deg) | `W_min` | ucbinary (`uc_membership_check`) |
|---|---|---|
| 0 | ≈ 0 (−3 × 10⁻¹⁷) | member (witness) |
| 5, 10, 20, 30, 35 | < 0 | non_member (certified B&B) |
| 39.5 | −5.5 × 10⁻⁴ | unknown at default budget |
| 38, 39, 39.5, 39.65, 39.7, 39.705 | < 0 | no verdict after ~50 min at 200 000 nodes (stopped) |
| 39.70962 | +1.4 × 10⁻⁸ | member (witness) |
| 39.70965, 39.7097, 39.7100, 39.7102, 39.7104 | > 0 | member (witness) |
| 39.716, 39.73, 39.8, 40, 42, 45 | > 0 | member (witness) |

- SPP's D1 strategy reproduces `p_Q` to machine precision for all θ ≥ θ* = 39.710440°, where `s₆₀ = 0`. Below θ* it has a negative weight. Their θ = 0 strategy is also exact.
- `W_min = 0` at θ_W = 39.709615°.
- So for θ ∈ (θ_W, θ*), SPP have neither a violation of W nor a classical model. Our oracle supplies the classical models: the true boundary on this family is within 5 × 10⁻⁶ degrees of θ_W.

The claim that W is "tight on the classical boundary" of this family is therefore correct, but SPP's own evidence does not establish it; at four significant figures the two thresholds look equal.

## 5. The dispute about the I′ bound of Lauand et al.

SPP §VIII and App. D.2 say that the I′ ≤ 2.562 bound of Lauand, Poderini, Rabelo and Chaves (PRL 135, 090201) is wrong, and that the correct bound is 2.603.
- D2 is a UC member: our oracle finds a witness, and their D3 strategy reproduces D2 to 6 × 10⁻¹⁷.
- On the arXiv record: v1 of arXiv:2404.12790 gives the bound √3/2 + 6/7 ≈ 2.562278895 for its penalized inequality (9). v2 (12 Oct 2026) separates I (the E± subspace, bound 2.562) from I′ (with penalties) and states C_I′ = 11/6 + 4√3/9 ≈ 2.60313, with a classical strategy reaching 2.60311.
- So SPP's value agrees with what the authors already had; the correction is valid only against v1, and presumably against the published PRL, which I did not check.
- I did not check SPP's separate claim that Lauand et al.'s measurement-noise model is unphysical.

## 6. What each work has that the other lacks

**In SPP only:**
- the witness W with an analytic proof;
- quantum distributions and noise-robustness thresholds;
- a comparison with the quantum witnesses of Lauand et al.

**In this repository only:**
- Lean proofs (transport theorem, SCM-to-bilinear reduction, Evans 4.2 equivalence, non-convexity, Orbit-24, cross-ratio, k159, the `p4050`/`pK159` incompleteness results);
- the facet reduction 224 → 204;
- elimination of `t` and `s`;
- a certified membership decision procedure with distance bounds;
- ATE identified sets, including disconnectedness;
- the IV / Manski / Balke–Pearl comparisons;
- general finite alphabets for the bilinear reduction.

## 7. Suggested follow-ups for the repository

1. **W as a fast certificate.** Add W (all 64 relabelings) to the certificate stage of `uc_membership_check()`, next to Evans, k159 and the cross-ratio law. It is valid by SPP Thm 1, cheap, and decides cases the B&B finds hard (e.g. θ = 39.5°).
2. **Formalize `W ≥ 0` in Lean.** The proof only uses Cauchy–Schwarz and set bookkeeping on the 4 × 60 deterministic form, or equivalently on `ucForward α β q`.
3. **Use the full order-64 group.** Apply the k159 and cross-ratio checks over all 64 relabelings (k159 goes from 5/33 to 7/33 with no false rejections on the 619 members). Document the 12-class facet structure. Note that the 126-cut relaxation is not closed under per-arm relabelings; closing it gives a tighter, symmetric relaxation.
4. **Cite SPP** in the README and the characterization vignette as an independent, informal derivation of `binary_UC_iff_cuts`.
5. **Possibly write to the authors** about: the 20 redundant inequalities (sums of Evans 4.2); the identity C30o = Evans (2012) Thm 4.2; the θ_W / θ* gap and our witnesses filling it; the β₇ typo; and Lauand et al.'s v2 revision.

## Reproducing

Run from this directory. The scripts load the package with `pkgload::load_all("../../r-pkg")`.

| Script | What it checks | Run time |
|---|---|---|
| `s1_structure.R` | Inequalities, redundancy, group, orbits | ~1 min |
| `s2_witness.R` | W validity and detection; writes `outputs/dirichlet.rds` | ~2–6 min |
| `s3_quantum.R` | `p_Q` vs Eq. (14), the A31 model, D1/D2/D3 | seconds |
| `s4_family.R <thetas> <phi1> <phi2> <max_nodes>` | ucbinary verdicts on the family | seconds to hours per point |
| `s5_extra.R` | F vs Evans; W-only detections certified | ~5 min |
| `s6_k159.R` | k159 and cross-ratio over 64 relabelings | ~1 min |
| `s7_root.R` | θ_W, θ*, and the sign of W near θ = 0 | seconds |
