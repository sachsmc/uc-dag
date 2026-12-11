/-
Copyright (c) 2026 Michael C. Sachs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UCConstraints.BinaryCube

/-!
# Interventional coordinates and the Orbit-7 cuts

A distribution `α` on the four `Z`-response types has three free numbers. Rather than the
four masses, this chapter uses coordinates with a causal meaning:

* `a₀ = P(Z(0) = 0)` and `a₁ = P(Z(1) = 0)`, the *interventional marginals*: what the
  distribution of `Z` would be if everyone were given treatment `0`, or treatment `1`;
* `s = P(Z(0) = 0, Z(1) = 0)`, the *coupling*: how the two potential outcomes of one unit are
  related. No experiment that assigns each unit one treatment observes it directly.

Likewise `b₀ = P(Y(0) = 0)`, `b₁ = P(Y(1) = 0)` and `t = P(Y(0) = 0, Y(1) = 0)` describe
`β`. The four masses are then `s`, `a₀ - s`, `a₁ - s` and `1 - a₀ - a₁ + s`, and `α` is a
distribution exactly when `s` lies in the Fréchet interval
`[max(0, a₀ + a₁ - 1), min(a₀, a₁)]` (`alphaOf_mem_iff`).

In these coordinates the cuts sort themselves by what they can see.

* Orbit 1 (Evans's bounds) sees only the interventional marginals of one arm.
* Orbit 7 cuts see the coupling of one variable but only one arm of the other. Cut 141 traps
  the piles with `Z(0) = 0` and `Y(1) = Z(1)`; its trapped mass `s · b₁ + (a₀ - s)(1 - b₁)`
  involves `s` but not `t` (`uc_orbit7_cut141`). Cut 143 is its mirror image, free of `s`
  (`uc_orbit7_cut143`).
* Other cuts, such as those of Orbit 24, involve the product `s · t`.

Cut and orbit numbers are those of the R package (`uc_build_cuts()` in
`r-pkg/R/cuts.R`), where the 204 facet cuts are numbered and sorted into 24 orbits under a
global relabeling of `X`, `Y`, `Z` together with the swap of `Y` and `Z`. Flipping `Y`, or
`Z`, in a single arm of `X` is a symmetry too; these moves generate a group of order 64,
under which the 204 facets fall into 12 classes, each a union of the 24 orbits (the R
function `uc_symmetries_full()`). Lean does not use that enumeration; each theorem below
names its cut by the sets `E₀` and `E₁`.

## Results

1. The coordinates (`alphaOf`, `betaOf`), with `alphaOf_mem_iff`, `betaOf_mem_iff`, and the
   converse that every distribution has this form (`exists_alphaOf_eq`, `exists_betaOf_eq`).
2. The Orbit-7 cuts 141 and 143.
3. A polynomial inequality in `p` alone (`uc_k159_poly`), obtained by eliminating all six
   coordinates from five cuts of Orbits 1 and 7.
4. A distribution `pK159` and one pair `(α, β)` that satisfy every Orbit-1 and Orbit-24 cut,
   although `pK159` is not UC (`orbit24_incomplete_for_UC`). So these two orbits, which
   suffice on the anti-diagonal face, do not characterize the model.
5. A necessary condition from six cuts of Orbits 1, 15 and 17 (`uc_d175_cuts`).
-/

namespace UCConstraints

section BinaryCubeAlgebraic

/-- The distribution of `Z`-response types with interventional marginals
`a₀ = P(Z(0) = 0)`, `a₁ = P(Z(1) = 0)` and coupling `s = P(Z(0) = 0, Z(1) = 0)`. -/
def alphaOf (a₀ a₁ s : ℝ) : RespZ Bool Bool → ℝ := fun rZ =>
  match rZ false, rZ true with
  | false, false => s
  | true,  false => a₁ - s
  | false, true  => a₀ - s
  | true,  true  => 1 - a₀ - a₁ + s

/-- The distribution of `Y`-response types with interventional marginals
`b₀ = P(Y(0) = 0)`, `b₁ = P(Y(1) = 0)` and coupling `t = P(Y(0) = 0, Y(1) = 0)`. -/
def betaOf (b₀ b₁ t : ℝ) : RespY Bool Bool → ℝ := fun rY =>
  match rY false, rY true with
  | false, false => t
  | true,  false => b₁ - t
  | false, true  => b₀ - t
  | true,  true  => 1 - b₀ - b₁ + t

@[simp] lemma alphaOf_mk (a₀ a₁ s : ℝ) (z₀ z₁ : Bool) :
    alphaOf a₀ a₁ s (mkRespZ z₀ z₁) =
      match z₀, z₁ with
      | false, false => s
      | true,  false => a₁ - s
      | false, true  => a₀ - s
      | true,  true  => 1 - a₀ - a₁ + s := by
  simp [alphaOf]

@[simp] lemma betaOf_mk (b₀ b₁ t : ℝ) (y₀ y₁ : Bool) :
    betaOf b₀ b₁ t (mkRespY y₀ y₁) =
      match y₀, y₁ with
      | false, false => t
      | true,  false => b₁ - t
      | false, true  => b₀ - t
      | true,  true  => 1 - b₀ - b₁ + t := by
  simp [betaOf]

/-- `alphaOf a₀ a₁ s` is a distribution exactly when the coupling `s` lies in the Fréchet
interval `[max(0, a₀ + a₁ - 1), min(a₀, a₁)]`. -/
theorem alphaOf_mem_iff (a₀ a₁ s : ℝ) :
    alphaOf a₀ a₁ s ∈ stdSimplex ℝ (RespZ Bool Bool) ↔
      0 ≤ s ∧ s ≤ a₀ ∧ s ≤ a₁ ∧ a₀ + a₁ - 1 ≤ s := by
  constructor
  · rintro ⟨hnn, _⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := hnn (mkRespZ false false); simp only [alphaOf_mk] at h; exact h
    · have h := hnn (mkRespZ false true); simp only [alphaOf_mk] at h; linarith
    · have h := hnn (mkRespZ true false); simp only [alphaOf_mk] at h; linarith
    · have h := hnn (mkRespZ true true); simp only [alphaOf_mk] at h; linarith
  · rintro ⟨h0, ha0, ha1, hsum⟩
    refine ⟨fun rZ => ?_, ?_⟩
    · cases h0' : rZ false <;> cases h1' : rZ true <;>
        · simp [alphaOf, h0', h1']; linarith
    · rw [← Equiv.sum_comp respZEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool]
      simp_rw [Fintype.sum_bool]
      simp only [respZEquiv, Equiv.coe_fn_symm_mk, alphaOf_mk]
      ring

/-- `betaOf b₀ b₁ t` is a distribution exactly when `t` lies in
`[max(0, b₀ + b₁ - 1), min(b₀, b₁)]`. -/
theorem betaOf_mem_iff (b₀ b₁ t : ℝ) :
    betaOf b₀ b₁ t ∈ stdSimplex ℝ (RespY Bool Bool) ↔
      0 ≤ t ∧ t ≤ b₀ ∧ t ≤ b₁ ∧ b₀ + b₁ - 1 ≤ t := by
  constructor
  · rintro ⟨hnn, _⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := hnn (mkRespY false false); simp only [betaOf_mk] at h; exact h
    · have h := hnn (mkRespY false true); simp only [betaOf_mk] at h; linarith
    · have h := hnn (mkRespY true false); simp only [betaOf_mk] at h; linarith
    · have h := hnn (mkRespY true true); simp only [betaOf_mk] at h; linarith
  · rintro ⟨h0, hb0, hb1, hsum⟩
    refine ⟨fun rY => ?_, ?_⟩
    · cases h0' : rY false <;> cases h1' : rY true <;>
        · simp [betaOf, h0', h1']; linarith
    · rw [← Equiv.sum_comp respYEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool]
      simp_rw [Fintype.sum_bool]
      simp only [respYEquiv, Equiv.coe_fn_symm_mk, betaOf_mk]
      ring

/-- Every distribution of `Z`-response types is `alphaOf a₀ a₁ s` for some admissible
coordinates. -/
theorem exists_alphaOf_eq {α : RespZ Bool Bool → ℝ}
    (hα : α ∈ stdSimplex ℝ (RespZ Bool Bool)) :
    ∃ a₀ a₁ s : ℝ,
      a₀ ∈ Set.Icc (0 : ℝ) 1 ∧ a₁ ∈ Set.Icc (0 : ℝ) 1 ∧
      0 ≤ s ∧ s ≤ a₀ ∧ s ≤ a₁ ∧ a₀ + a₁ - 1 ≤ s ∧
      α = alphaOf a₀ a₁ s := by
  let a₀ := α (mkRespZ false false) + α (mkRespZ false true)
  let a₁ := α (mkRespZ false false) + α (mkRespZ true false)
  let s := α (mkRespZ false false)
  have hsum : α (mkRespZ true true) + α (mkRespZ true false) +
      (α (mkRespZ false true) + α (mkRespZ false false)) = 1 := by
    have h := hα.2
    rw [← Equiv.sum_comp respZEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool] at h
    simp_rw [Fintype.sum_bool] at h
    simpa [respZEquiv] using h
  refine ⟨a₀, a₁, s, ?_, ?_, hα.1 _, ?_, ?_, ?_, ?_⟩
  · refine ⟨add_nonneg (hα.1 _) (hα.1 _), ?_⟩
    dsimp [a₀]; linarith [hα.1 (mkRespZ true true), hα.1 (mkRespZ true false)]
  · refine ⟨add_nonneg (hα.1 _) (hα.1 _), ?_⟩
    dsimp [a₁]; linarith [hα.1 (mkRespZ true true), hα.1 (mkRespZ false true)]
  · dsimp [s, a₀]; linarith [hα.1 (mkRespZ false true)]
  · dsimp [s, a₁]; linarith [hα.1 (mkRespZ true false)]
  · dsimp [a₀, a₁, s]; linarith [hα.1 (mkRespZ true true)]
  · funext rZ
    have hrZ : rZ = mkRespZ (rZ false) (rZ true) := by funext b; cases b <;> rfl
    rw [hrZ]
    cases rZ false <;> cases rZ true <;> (simp [alphaOf_mk, a₀, a₁, s]; try linarith)

/-- Every distribution of `Y`-response types is `betaOf b₀ b₁ t` for some admissible
coordinates. -/
theorem exists_betaOf_eq {β : RespY Bool Bool → ℝ}
    (hβ : β ∈ stdSimplex ℝ (RespY Bool Bool)) :
    ∃ b₀ b₁ t : ℝ,
      b₀ ∈ Set.Icc (0 : ℝ) 1 ∧ b₁ ∈ Set.Icc (0 : ℝ) 1 ∧
      0 ≤ t ∧ t ≤ b₀ ∧ t ≤ b₁ ∧ b₀ + b₁ - 1 ≤ t ∧
      β = betaOf b₀ b₁ t := by
  let b₀ := β (mkRespY false false) + β (mkRespY false true)
  let b₁ := β (mkRespY false false) + β (mkRespY true false)
  let t := β (mkRespY false false)
  have hsum : β (mkRespY true true) + β (mkRespY true false) +
      (β (mkRespY false true) + β (mkRespY false false)) = 1 := by
    have h := hβ.2
    rw [← Equiv.sum_comp respYEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool] at h
    simp_rw [Fintype.sum_bool] at h
    simpa [respYEquiv] using h
  refine ⟨b₀, b₁, t, ?_, ?_, hβ.1 _, ?_, ?_, ?_, ?_⟩
  · refine ⟨add_nonneg (hβ.1 _) (hβ.1 _), ?_⟩
    dsimp [b₀]; linarith [hβ.1 (mkRespY true true), hβ.1 (mkRespY true false)]
  · refine ⟨add_nonneg (hβ.1 _) (hβ.1 _), ?_⟩
    dsimp [b₁]; linarith [hβ.1 (mkRespY true true), hβ.1 (mkRespY false true)]
  · dsimp [t, b₀]; linarith [hβ.1 (mkRespY false true)]
  · dsimp [t, b₁]; linarith [hβ.1 (mkRespY true false)]
  · dsimp [b₀, b₁, t]; linarith [hβ.1 (mkRespY true true)]
  · funext rY
    have hrY : rY = mkRespY (rY false) (rY true) := by funext b; cases b <;> rfl
    rw [hrY]
    cases rY false <;> cases rY true <;> (simp [betaOf_mk, b₀, b₁, t]; try linarith)

/-!
## The Orbit-7 cuts

Each cut below is stated for coordinates `(a₀, a₁, s, b₀, b₁, t)` that satisfy all cut
inequalities, which is what `binary_UC_iff_cuts` provides for a UC distribution. Elements of
`E₀` and `E₁` are `(y, z)` cells.
-/

/-- **Cut 141 (Orbit 7).** `E₀ = {(0, 0), (1, 0)}` (`Z(0) = 0`) and `E₁ = {(0, 0), (1, 1)}`
(`Y(1) = Z(1)`). The trapped mass `s · b₁ + (a₀ - s)(1 - b₁)` does not involve `t`. -/
theorem uc_orbit7_cut141 {p : BinCubeDist} {a₀ a₁ s b₀ b₁ t : ℝ}
    (hcuts : ∀ (E₀ E₁ : Finset (Bool × Bool)),
      ∑ yz₀ ∈ E₀, ∑ yz₁ ∈ E₁,
        alphaOf a₀ a₁ s (mkRespZ yz₀.2 yz₁.2) * betaOf b₀ b₁ t (mkRespY yz₀.1 yz₁.1) ≤
        ∑ yz ∈ E₀, p (false, yz.1, yz.2) + ∑ yz ∈ E₁, p (true, yz.1, yz.2)) :
    s * b₁ + (a₀ - s) * (1 - b₁) ≤
      p (false, false, false) + p (false, true, false) +
      p (true, false, false) + p (true, true, true) := by
  let E₀ : Finset (Bool × Bool) := {(false, false), (true, false)}
  let E₁ : Finset (Bool × Bool) := {(false, false), (true, true)}
  have h := hcuts E₀ E₁
  have hE0 : ∀ (f : Bool × Bool → ℝ), ∑ yz ∈ E₀, f yz = f (false, false) + f (true, false) := by
    intro f; dsimp [E₀]; rw [Finset.sum_insert (by simp), Finset.sum_singleton]
  have hE1 : ∀ (f : Bool × Bool → ℝ), ∑ yz ∈ E₁, f yz = f (false, false) + f (true, true) := by
    intro f; dsimp [E₁]; rw [Finset.sum_insert (by simp), Finset.sum_singleton]
  simp_rw [hE0] at h
  simp_rw [hE1] at h
  simp only [alphaOf_mk, betaOf_mk] at h
  linarith

/-- **Cut 143 (Orbit 7).** `E₀ = {(0, 0), (0, 1)}` (`Y(0) = 0`) and `E₁ = {(0, 0), (1, 1)}`
(`Y(1) = Z(1)`). The trapped mass `t · a₁ + (b₀ - t)(1 - a₁)` does not involve `s`. -/
theorem uc_orbit7_cut143 {p : BinCubeDist} {a₀ a₁ s b₀ b₁ t : ℝ}
    (hcuts : ∀ (E₀ E₁ : Finset (Bool × Bool)),
      ∑ yz₀ ∈ E₀, ∑ yz₁ ∈ E₁,
        alphaOf a₀ a₁ s (mkRespZ yz₀.2 yz₁.2) * betaOf b₀ b₁ t (mkRespY yz₀.1 yz₁.1) ≤
        ∑ yz ∈ E₀, p (false, yz.1, yz.2) + ∑ yz ∈ E₁, p (true, yz.1, yz.2)) :
    t * a₁ + (b₀ - t) * (1 - a₁) ≤
      p (false, false, false) + p (false, false, true) +
      p (true, false, false) + p (true, true, true) := by
  let E₀ : Finset (Bool × Bool) := {(false, false), (false, true)}
  let E₁ : Finset (Bool × Bool) := {(false, false), (true, true)}
  have h := hcuts E₀ E₁
  have hE0 : ∀ (f : Bool × Bool → ℝ), ∑ yz ∈ E₀, f yz = f (false, false) + f (false, true) := by
    intro f; dsimp [E₀]; rw [Finset.sum_insert (by simp), Finset.sum_singleton]
  have hE1 : ∀ (f : Bool × Bool → ℝ), ∑ yz ∈ E₁, f yz = f (false, false) + f (true, true) := by
    intro f; dsimp [E₁]; rw [Finset.sum_insert (by simp), Finset.sum_singleton]
  simp_rw [hE0] at h
  simp_rw [hE1] at h
  simp only [alphaOf_mk, betaOf_mk] at h
  linarith

/-!
## A polynomial inequality in `p` alone

Three single-cell bounds (cuts 99, 127 and 176 of Orbit 1) and the two Orbit-7 cuts 141 and
143 involve all six coordinates. For the distribution `pK159` below they have no common
solution (the exploratory R scripts in `r-pkg/exploratory/` select these five cuts as a
candidate minimal infeasible subset for `pK159`; minimality is not proved in Lean or
re-verified in the package test suite). Eliminating the six coordinates from these five
inequalities by hand, without square roots, leaves an inequality in `p` alone. Write
`U₁₄₁ = p(0,0,0) + p(0,1,0) + p(1,0,0) + p(1,1,1)` and
`U₁₄₃ = p(0,0,0) + p(0,0,1) + p(1,0,0) + p(1,1,1)` for the right-hand sides of cuts 141 and
143. In the regime where `p(1,0,1) > 1/2`, `p(1,1,0) > 0` and both `U₁₄₁` and `U₁₄₃` are
small (made precise by the hypotheses), every UC distribution satisfies
`p(0,0,0) · p(1,1,0) ≤ U₁₄₁ · U₁₄₃`.
-/

/-- **Orbit 1 (`cut 99`)**: `a₀ * b₀ ≥ p (false, false, false)`. -/
private lemma uc_orbit1_cut99 {p : BinCubeDist} {a₀ a₁ s b₀ b₁ t : ℝ}
    (hp : p ∈ stdSimplex ℝ (Bool × Bool × Bool))
    (hcuts : ∀ (E₀ E₁ : Finset (Bool × Bool)),
      ∑ yz₀ ∈ E₀, ∑ yz₁ ∈ E₁,
        alphaOf a₀ a₁ s (mkRespZ yz₀.2 yz₁.2) * betaOf b₀ b₁ t (mkRespY yz₀.1 yz₁.1) ≤
        ∑ yz ∈ E₀, p (false, yz.1, yz.2) + ∑ yz ∈ E₁, p (true, yz.1, yz.2)) :
    p (false, false, false) ≤ a₀ * b₀ := by
  let E₀ : Finset (Bool × Bool) := {(true, false), (false, true), (true, true)}
  let E₁ : Finset (Bool × Bool) := Finset.univ
  have h := hcuts E₀ E₁
  have hE0_sum : ∀ (f : Bool × Bool → ℝ),
      ∑ yz ∈ E₀, f yz = f (true, false) + f (false, true) + f (true, true) := by
    intro f; dsimp [E₀]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    ring
  have hLHS : (∑ yz₀ ∈ E₀, ∑ yz₁ ∈ E₁,
      alphaOf a₀ a₁ s (mkRespZ yz₀.2 yz₁.2) * betaOf b₀ b₁ t (mkRespY yz₀.1 yz₁.1)) =
      1 - a₀ * b₀ := by
    rw [hE0_sum]
    simp only [E₁, Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk]
    ring
  have hRHS : (∑ yz ∈ E₀, p (false, yz.1, yz.2)) + (∑ yz ∈ E₁, p (true, yz.1, yz.2)) =
      1 - p (false, false, false) := by
    rw [hE0_sum]
    have htot := hp.2
    rw [Fintype.sum_prod_type, Fintype.sum_bool] at htot
    simp only [E₁, Fintype.sum_prod_type, Fintype.sum_bool] at htot ⊢
    linarith
  rw [hLHS, hRHS] at h
  linarith

/-- **Orbit 1 (`cut 176`)**: `p (true, true, false) ≤ a₁ * (1 - b₁)`. -/
private lemma uc_orbit1_cut176 {p : BinCubeDist} {a₀ a₁ s b₀ b₁ t : ℝ}
    (hp : p ∈ stdSimplex ℝ (Bool × Bool × Bool))
    (hcuts : ∀ (E₀ E₁ : Finset (Bool × Bool)),
      ∑ yz₀ ∈ E₀, ∑ yz₁ ∈ E₁,
        alphaOf a₀ a₁ s (mkRespZ yz₀.2 yz₁.2) * betaOf b₀ b₁ t (mkRespY yz₀.1 yz₁.1) ≤
        ∑ yz ∈ E₀, p (false, yz.1, yz.2) + ∑ yz ∈ E₁, p (true, yz.1, yz.2)) :
    p (true, true, false) ≤ a₁ * (1 - b₁) := by
  let E₀ : Finset (Bool × Bool) := Finset.univ
  let E₁ : Finset (Bool × Bool) := {(false, false), (false, true), (true, true)}
  have h := hcuts E₀ E₁
  have hE1_sum : ∀ (f : Bool × Bool → ℝ),
      ∑ yz ∈ E₁, f yz = f (false, false) + f (false, true) + f (true, true) := by
    intro f; dsimp [E₁]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    ring
  have hLHS : (∑ yz₀ ∈ E₀, ∑ yz₁ ∈ E₁,
      alphaOf a₀ a₁ s (mkRespZ yz₀.2 yz₁.2) * betaOf b₀ b₁ t (mkRespY yz₀.1 yz₁.1)) =
      1 - a₁ * (1 - b₁) := by
    simp_rw [hE1_sum]
    simp only [E₀, Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk]
    ring
  have hRHS : (∑ yz ∈ E₀, p (false, yz.1, yz.2)) + (∑ yz ∈ E₁, p (true, yz.1, yz.2)) =
      1 - p (true, true, false) := by
    rw [hE1_sum]
    have htot := hp.2
    rw [Fintype.sum_prod_type, Fintype.sum_bool] at htot
    simp only [E₀, Fintype.sum_prod_type, Fintype.sum_bool] at htot ⊢
    linarith
  rw [hLHS, hRHS] at h
  linarith

/-- **Orbit 1 (`cut 127`)**: `p (true, false, true) ≤ (1 - a₁) * b₁`. -/
private lemma uc_orbit1_cut127 {p : BinCubeDist} {a₀ a₁ s b₀ b₁ t : ℝ}
    (hp : p ∈ stdSimplex ℝ (Bool × Bool × Bool))
    (hcuts : ∀ (E₀ E₁ : Finset (Bool × Bool)),
      ∑ yz₀ ∈ E₀, ∑ yz₁ ∈ E₁,
        alphaOf a₀ a₁ s (mkRespZ yz₀.2 yz₁.2) * betaOf b₀ b₁ t (mkRespY yz₀.1 yz₁.1) ≤
        ∑ yz ∈ E₀, p (false, yz.1, yz.2) + ∑ yz ∈ E₁, p (true, yz.1, yz.2)) :
    p (true, false, true) ≤ (1 - a₁) * b₁ := by
  let E₀ : Finset (Bool × Bool) := Finset.univ
  let E₁ : Finset (Bool × Bool) := {(false, false), (true, false), (true, true)}
  have h := hcuts E₀ E₁
  have hE1_sum : ∀ (f : Bool × Bool → ℝ),
      ∑ yz ∈ E₁, f yz = f (false, false) + f (true, false) + f (true, true) := by
    intro f; dsimp [E₁]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    ring
  have hLHS : (∑ yz₀ ∈ E₀, ∑ yz₁ ∈ E₁,
      alphaOf a₀ a₁ s (mkRespZ yz₀.2 yz₁.2) * betaOf b₀ b₁ t (mkRespY yz₀.1 yz₁.1)) =
      1 - (1 - a₁) * b₁ := by
    simp_rw [hE1_sum]
    simp only [E₀, Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk]
    ring
  have hRHS : (∑ yz ∈ E₀, p (false, yz.1, yz.2)) + (∑ yz ∈ E₁, p (true, yz.1, yz.2)) =
      1 - p (true, false, true) := by
    rw [hE1_sum]
    have htot := hp.2
    rw [Fintype.sum_prod_type, Fintype.sum_bool] at htot
    simp only [E₀, Fintype.sum_prod_type, Fintype.sum_bool] at htot ⊢
    linarith
  rw [hLHS, hRHS] at h
  linarith

/-- **A polynomial inequality from Orbits 1 and 7.** If `p` is UC, `p(1,0,1) > 1/2`,
`p(1,1,0) > 0`, and `U₁₄₁ · (1 - p(1,0,1))` and `U₁₄₃ · (1 - p(1,0,1))` are both less than
`p(1,0,1) · p(1,1,0)`, then `p(0,0,0) · p(1,1,0) ≤ U₁₄₁ · U₁₄₃`. Here `U₁₄₁` and `U₁₄₃` are
the right-hand sides of cuts 141 and 143. -/
theorem uc_k159_poly {p : BinCubeDist}
    (hp : p ∈ stdSimplex ℝ (Bool × Bool × Bool)) (huc : InUCModel p)
    (hp101_gt : 1 / 2 < p (true, false, true))
    (hp110_pos : 0 < p (true, true, false))
    (hU141_lt : (p (false, false, false) + p (false, true, false) +
        p (true, false, false) + p (true, true, true)) * (1 - p (true, false, true)) <
      p (true, false, true) * p (true, true, false))
    (hU143_lt : (p (false, false, false) + p (false, false, true) +
        p (true, false, false) + p (true, true, true)) * (1 - p (true, false, true)) <
      p (true, false, true) * p (true, true, false)) :
    p (false, false, false) * p (true, true, false) ≤
      (p (false, false, false) + p (false, true, false) +
        p (true, false, false) + p (true, true, true)) *
      (p (false, false, false) + p (false, false, true) +
        p (true, false, false) + p (true, true, true)) := by
  obtain ⟨α, hα, β, hβ, hcuts⟩ := (binary_UC_iff_cuts p hp).1 huc
  obtain ⟨a₀, a₁, s, ha₀, ha₁, hs0, hsa0, hsa1, hsum_a, rfl⟩ := exists_alphaOf_eq hα
  obtain ⟨b₀, b₁, t, hb₀, hb₁, ht0, htb0, htb1, hsum_b, rfl⟩ := exists_betaOf_eq hβ
  have h99 := uc_orbit1_cut99 hp hcuts
  have h127 := uc_orbit1_cut127 hp hcuts
  have h176 := uc_orbit1_cut176 hp hcuts
  have h141 := uc_orbit7_cut141 hcuts
  have h143 := uc_orbit7_cut143 hcuts
  let U141 := p (false, false, false) + p (false, true, false) +
    p (true, false, false) + p (true, true, true)
  let U143 := p (false, false, false) + p (false, false, true) +
    p (true, false, false) + p (true, true, true)
  have hU141_nn : 0 ≤ U141 := by
    dsimp [U141]
    linarith [hp.1 (false, false, false), hp.1 (false, true, false),
      hp.1 (true, false, false), hp.1 (true, true, true)]
  have hU143_nn : 0 ≤ U143 := by
    dsimp [U143]
    linarith [hp.1 (false, false, false), hp.1 (false, false, true),
      hp.1 (true, false, false), hp.1 (true, true, true)]
  -- Bounds on a₁, b₁ from cut 127 and cut 176:
  have ha1_pos : 0 < a₁ := by
    by_contra hle
    have ha0' : a₁ = 0 := le_antisymm (not_lt.1 hle) ha₁.1
    rw [ha0', zero_mul] at h176
    linarith
  have h1ma1_pos : 0 < 1 - a₁ := by
    by_contra hle
    have : 1 - a₁ ≤ 0 := not_lt.1 hle
    have : (1 - a₁) * b₁ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this hb₁.1
    linarith
  have hb1_lb : p (true, false, true) ≤ b₁ := by
    have : (1 - a₁) * b₁ ≤ 1 * b₁ := mul_le_mul_of_nonneg_right (by linarith [ha₁.1]) hb₁.1
    linarith
  have hb1_gt_half : 1 / 2 < b₁ := by linarith
  have h1mb1_pos : 0 < 1 - b₁ := by
    by_contra hle
    have : 1 - b₁ ≤ 0 := not_lt.1 hle
    have : a₁ * (1 - b₁) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha₁.1 this
    linarith
  have ha1_lt_half : a₁ < 1 / 2 := by
    have : (1 - a₁) * b₁ ≤ (1 - a₁) * 1 := mul_le_mul_of_nonneg_left hb₁.2 (by linarith [ha₁.2])
    linarith
  -- Eliminate s in cut 141:
  have ha0_plus_a1 : a₀ + a₁ ≤ 1 := by
    by_contra hgt
    have hge : 1 ≤ a₀ + a₁ := le_of_not_ge hgt
    have hlow : (1 - a₁) * (1 - b₁) ≤ s * b₁ + (a₀ - s) * (1 - b₁) := by nlinarith
    have hprod_lb : p (true, false, true) * p (true, true, false) ≤
        (1 - a₁) * (1 - b₁) * (1 - p (true, false, true)) := by
      have ha1_ub : a₁ ≤ 1 - p (true, false, true) := by
        have : (1 - a₁) * b₁ ≤ (1 - a₁) * 1 :=
          mul_le_mul_of_nonneg_left hb₁.2 (by linarith [ha₁.2])
        linarith
      have h1 : p (true, false, true) * p (true, true, false) ≤ (1 - a₁) * (a₁ * (1 - b₁)) := by
        have h1a : p (true, false, true) ≤ 1 - a₁ := by
          have : (1 - a₁) * b₁ ≤ (1 - a₁) * 1 :=
            mul_le_mul_of_nonneg_left hb₁.2 (by linarith [ha₁.2])
          linarith
        exact mul_le_mul h1a h176 (le_of_lt hp110_pos) (by linarith [ha₁.2])
      have h2 : (1 - a₁) * (a₁ * (1 - b₁)) ≤ (1 - a₁) * (1 - b₁) * (1 - p (true, false, true)) := by
        have : (1 - a₁) * (a₁ * (1 - b₁)) = (1 - a₁) * (1 - b₁) * a₁ := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left ha1_ub (mul_nonneg (by linarith [ha₁.2]) (by linarith [hb₁.2]))
      exact le_trans h1 h2
    have hcontra : U141 * (1 - p (true, false, true)) ≥
        p (true, false, true) * p (true, true, false) := by
      have hU_ge : (1 - a₁) * (1 - b₁) ≤ U141 := le_trans hlow h141
      have h1p_nn : 0 ≤ 1 - p (true, false, true) := by
        have := hp.2
        rw [sum_bool_triple] at this
        linarith [hp.1 (false, false, false), hp.1 (false, false, true),
          hp.1 (false, true, false), hp.1 (false, true, true),
          hp.1 (true, false, false), hp.1 (true, true, false), hp.1 (true, true, true)]
      exact le_trans hprod_lb (mul_le_mul_of_nonneg_right hU_ge h1p_nn)
    change U141 * (1 - p (true, false, true)) < _ at hU141_lt
    linarith
  have ha0_bound : a₀ * (1 - b₁) ≤ U141 := by
    have hlow : a₀ * (1 - b₁) ≤ s * b₁ + (a₀ - s) * (1 - b₁) := by nlinarith
    exact le_trans hlow h141
  -- Eliminate t in cut 143:
  have hb0_le_b1 : b₀ ≤ b₁ := by
    by_contra hgt
    have hge : b₁ ≤ b₀ := le_of_not_ge hgt
    have hlow : a₁ * b₁ ≤ t * a₁ + (b₀ - t) * (1 - a₁) := by nlinarith
    have hprod_lb : p (true, false, true) * p (true, true, false) ≤
        a₁ * b₁ * (1 - p (true, false, true)) := by
      have h1mb1_ub : 1 - b₁ ≤ 1 - p (true, false, true) := by linarith [hb1_lb]
      have h1 : p (true, false, true) * p (true, true, false) ≤ b₁ * (a₁ * (1 - b₁)) :=
        mul_le_mul hb1_lb h176 (le_of_lt hp110_pos) hb₁.1
      have h2 : b₁ * (a₁ * (1 - b₁)) ≤ a₁ * b₁ * (1 - p (true, false, true)) := by
        have : b₁ * (a₁ * (1 - b₁)) = a₁ * b₁ * (1 - b₁) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left h1mb1_ub (mul_nonneg ha₁.1 hb₁.1)
      exact le_trans h1 h2
    have hcontra : U143 * (1 - p (true, false, true)) ≥
        p (true, false, true) * p (true, true, false) := by
      have hU_ge : a₁ * b₁ ≤ U143 := le_trans hlow h143
      have h1p_nn : 0 ≤ 1 - p (true, false, true) := by
        have := hp.2
        rw [sum_bool_triple] at this
        linarith [hp.1 (false, false, false), hp.1 (false, false, true),
          hp.1 (false, true, false), hp.1 (false, true, true),
          hp.1 (true, false, false), hp.1 (true, true, false), hp.1 (true, true, true)]
      exact le_trans hprod_lb (mul_le_mul_of_nonneg_right hU_ge h1p_nn)
    change U143 * (1 - p (true, false, true)) < _ at hU143_lt
    linarith
  have hb0_bound : b₀ * a₁ ≤ U143 := by
    have hlow : b₀ * a₁ ≤ t * a₁ + (b₀ - t) * (1 - a₁) := by nlinarith
    exact le_trans hlow h143
  -- Combine a₀*(1-b₁) ≤ U141, b₀*a₁ ≤ U143, p₀₀₀ ≤ a₀*b₀, p₁₁₀ ≤ a₁*(1-b₁):
  have hmul_ab : (a₀ * b₀) * (a₁ * (1 - b₁)) ≤ U141 * U143 := by
    have h1 : (a₀ * (1 - b₁)) * (b₀ * a₁) ≤ U141 * U143 :=
      mul_le_mul ha0_bound hb0_bound (mul_nonneg hb₀.1 ha₁.1) hU141_nn
    linarith
  have hp_mul : p (false, false, false) * p (true, true, false) ≤
      (a₀ * b₀) * (a₁ * (1 - b₁)) :=
    mul_le_mul h99 h176 (le_of_lt hp110_pos) (mul_nonneg ha₀.1 hb₀.1)
  exact le_trans hp_mul hmul_ab

/-!
## Orbits 1 and 24 are not enough

On the anti-diagonal face, Orbits 1 and 24 already give the cross-ratio law. Off that face
they do not suffice. The distribution `pK159` satisfies all eight Orbit-1 cuts and both
Orbit-24 cuts for one pair `(α, β)`, yet it breaks `uc_k159_poly`, so it is not UC. The
Orbit-7 cuts, which see the coupling of one variable across both arms, are what rule it out.
-/

/-- The distribution `pK159`: `p(0,0,0) = 1/50`, `p(1,1,0) = 1/40`, `p(1,0,1) = 3/5`,
`p(0,1,1) = 71/200`, and zero elsewhere. -/
noncomputable def pK159 : BinCubeDist
  | (false, false, false) => 1 / 50
  | (true, true, false) => 1 / 40
  | (true, false, true) => 3 / 5
  | (false, true, true) => 71 / 200
  | _ => 0

lemma pK159_mem_stdSimplex : pK159 ∈ stdSimplex ℝ (Bool × Bool × Bool) := by
  refine ⟨fun xyz => ?_, ?_⟩
  · rcases xyz with ⟨x, y, z⟩
    cases x <;> cases y <;> cases z <;> norm_num [pK159]
  · rw [sum_bool_triple]
    norm_num [pK159]

/-- `pK159` satisfies Evans's condition. -/
lemma pK159_evansTheorem42 : EvansTheorem42 pK159 := by
  rw [evansTheorem42_iff_evansSingleCell pK159_mem_stdSimplex]
  intro ξ
  cases ξ
  · refine ⟨1 / 5, by norm_num, 1 / 5, by norm_num, ?_, ?_, ?_, ?_⟩ <;> norm_num [pK159]
  · refine ⟨1 / 5, by norm_num, 4 / 5, by norm_num, ?_, ?_, ?_, ?_⟩ <;> norm_num [pK159]

/-- The pair `α = alphaOf (1/5) (1/5) (1/5)`, `β = betaOf (1/5) (4/5) 0` satisfies, for
`pK159`, the single-cell bounds in both arms and the two Orbit-24 cuts (the `y = z` cells and
the `y ≠ z` cells). -/
theorem pK159_passes_evans_and_orbit24 :
    ∃ α ∈ stdSimplex ℝ (RespZ Bool Bool),
    ∃ β ∈ stdSimplex ℝ (RespY Bool Bool),
      (∀ ξ : Bool,
        let a := if ξ then 1 / 5 else 1 / 5
        let b := if ξ then 4 / 5 else 1 / 5
        pK159 (ξ, false, false) ≤ a * b ∧
        pK159 (ξ, false, true) ≤ (1 - a) * b ∧
        pK159 (ξ, true, false) ≤ a * (1 - b) ∧
        pK159 (ξ, true, true) ≤ (1 - a) * (1 - b)) ∧
      (∑ r : Bool → Bool, α r * β r) ≤
        pK159 (false, false, false) + pK159 (false, true, true) +
        pK159 (true, false, false) + pK159 (true, true, true) ∧
      (∑ r : Bool → Bool, α r * β (fun x => !(r x))) ≤
        pK159 (false, true, false) + pK159 (false, false, true) +
        pK159 (true, true, false) + pK159 (true, false, true) := by
  let α := alphaOf (1 / 5) (1 / 5) (1 / 5)
  let β := betaOf (1 / 5) (4 / 5) 0
  have hα : α ∈ stdSimplex ℝ (RespZ Bool Bool) := (alphaOf_mem_iff _ _ _).2 (by norm_num)
  have hβ : β ∈ stdSimplex ℝ (RespY Bool Bool) := (betaOf_mem_iff _ _ _).2 (by norm_num)
  refine ⟨α, hα, β, hβ, ?_, ?_, ?_⟩
  · intro ξ; cases ξ <;> norm_num [pK159]
  · rw [← Equiv.sum_comp respZEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    simp_rw [Fintype.sum_bool]
    simp only [respZEquiv, Equiv.coe_fn_symm_mk]
    dsimp [α, β]
    have hm : ∀ z₀ z₁ : Bool,
        alphaOf (1 / 5) (1 / 5) (1 / 5) (mkRespZ z₀ z₁) = alphaOf (1 / 5) (1 / 5) (1 / 5) (mkRespZ z₀ z₁) :=
      fun _ _ => rfl
    have heq : ∀ z₀ z₁ : Bool, mkRespZ z₀ z₁ = mkRespY z₀ z₁ := fun _ _ => rfl
    simp only [alphaOf_mk]
    simp_rw [heq, betaOf_mk]
    norm_num [pK159]
  · rw [← Equiv.sum_comp respZEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    simp_rw [Fintype.sum_bool]
    simp only [respZEquiv, Equiv.coe_fn_symm_mk]
    dsimp [α, β]
    have hnot : ∀ z₀ z₁ : Bool, (fun x => !(mkRespZ z₀ z₁ x)) = mkRespY (!z₀) (!z₁) := by
      intro z₀ z₁; funext b; cases b <;> rfl
    simp only [alphaOf_mk]
    simp_rw [hnot, betaOf_mk]
    norm_num [pK159]

/-- `pK159` is not UC: it breaks `uc_k159_poly`. -/
lemma pK159_not_inUCModel : ¬ InUCModel pK159 := by
  intro huc
  have h := uc_k159_poly pK159_mem_stdSimplex huc
    (by norm_num [pK159]) (by norm_num [pK159])
    (by norm_num [pK159]) (by norm_num [pK159])
  norm_num [pK159] at h

/-- The cut inequality of `binary_UC_iff_cuts` for one pair `(E₀, E₁)` of sets of `(y, z)`
cells: the piles trapped in `E₀` at `X = 0` and `E₁` at `X = 1` weigh at most what `p` puts
there. -/
def CutHolds (p : BinCubeDist) (α : RespZ Bool Bool → ℝ) (β : RespY Bool Bool → ℝ)
    (E₀ E₁ : Finset (Bool × Bool)) : Prop :=
  ∑ yz₀ ∈ E₀, ∑ yz₁ ∈ E₁, α (mkRespZ yz₀.2 yz₁.2) * β (mkRespY yz₀.1 yz₁.1) ≤
    ∑ yz ∈ E₀, p (false, yz.1, yz.2) + ∑ yz ∈ E₁, p (true, yz.1, yz.2)

/-- The eight Orbit-1 cuts, the single-cell bounds: `(all cells except (y, z), all cells)`
for `X = 0` and `(all cells, all cells except (y, z))` for `X = 1`. Leaving out the cell
`(y, z)` in arm `ξ` traps every pile except those that can reach the bin `(ξ, y, z)`. These are exactly the Orbit-1 rows of
`uc_build_cuts()` in `r-pkg/R/cuts.R` (checked by the R test suite). -/
def orbit1Pairs : List (Finset (Bool × Bool) × Finset (Bool × Bool)) :=
  [({(false, true), (true, false), (true, true)}, Finset.univ),
   ({(false, false), (true, false), (true, true)}, Finset.univ),
   ({(false, false), (false, true), (true, true)}, Finset.univ),
   ({(false, false), (false, true), (true, false)}, Finset.univ),
   (Finset.univ, {(false, true), (true, false), (true, true)}),
   (Finset.univ, {(false, false), (true, false), (true, true)}),
   (Finset.univ, {(false, false), (false, true), (true, true)}),
   (Finset.univ, {(false, false), (false, true), (true, false)})]

/-- The two Orbit-24 cuts: `E₀ = E₁ = {y = z}` and `E₀ = E₁ = {y ≠ z}` (the Orbit-24 rows of
`uc_build_cuts()`). -/
def orbit24Pairs : List (Finset (Bool × Bool) × Finset (Bool × Bool)) :=
  [({(false, false), (true, true)}, {(false, false), (true, true)}),
   ({(false, true), (true, false)}, {(false, true), (true, false)})]

/-- **Orbits 1 and 24 do not characterize the model.** There is a distribution, `pK159`,
and one pair `(α, β)` satisfying all eight Orbit-1 cuts and both Orbit-24 cuts, although the
distribution is not UC: it breaks the Orbit-1 and Orbit-7 inequality `uc_k159_poly`. -/
theorem orbit24_incomplete_for_UC :
    ∃ p ∈ stdSimplex ℝ (Bool × Bool × Bool),
      (∃ α ∈ stdSimplex ℝ (RespZ Bool Bool), ∃ β ∈ stdSimplex ℝ (RespY Bool Bool),
        ∀ E ∈ orbit1Pairs ++ orbit24Pairs, CutHolds p α β E.1 E.2) ∧
      ¬ InUCModel p := by
  refine ⟨pK159, pK159_mem_stdSimplex,
    ⟨alphaOf (1 / 5) (1 / 5) (1 / 5), (alphaOf_mem_iff _ _ _).2 (by norm_num),
     betaOf (1 / 5) (4 / 5) 0, (betaOf_mem_iff _ _ _).2 (by norm_num), ?_⟩,
    pK159_not_inUCModel⟩
  intro E hE
  simp only [orbit1Pairs, orbit24Pairs, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [CutHolds, Finset.sum_insert, Fintype.sum_prod_type, pK159] <;>
    norm_num

/-!
## Cuts from Orbits 15 and 17

The last result collects six cuts: three single-cell bounds and cuts 43, 23 and 95 from
Orbits 15 and 17. These six cuts come from the exploratory R scripts in `r-pkg/exploratory/`
as a candidate minimal infeasible subset for a randomly drawn distribution `d175` (that
minimality claim is exploratory only and is not proved in Lean or re-verified in the package
test suite). Unlike `uc_k159_poly`, the theorem keeps the coordinates; it states that some
admissible `(a₀, a₁, s, b₀, b₁, t)` satisfies all six cuts.
-/

/-- **A necessary condition from Orbits 1, 15 and 17.** For every UC distribution there are
admissible coordinates `(a₀, a₁, s, b₀, b₁, t)` satisfying three single-cell bounds and the
cuts 43, 23 and 95. -/
theorem uc_d175_cuts {p : BinCubeDist}
    (hp : p ∈ stdSimplex ℝ (Bool × Bool × Bool)) (huc : InUCModel p) :
    ∃ a₀ a₁ s b₀ b₁ t : ℝ,
      0 ≤ s ∧ s ≤ a₀ ∧ s ≤ a₁ ∧ a₀ + a₁ - 1 ≤ s ∧
      0 ≤ t ∧ t ≤ b₀ ∧ t ≤ b₁ ∧ b₀ + b₁ - 1 ≤ t ∧
      p (false, true, false) ≤ a₀ * (1 - b₀) ∧
      p (false, false, true) ≤ (1 - a₀) * b₀ ∧
      p (true, true, true) ≤ (1 - a₁) * (1 - b₁) ∧
      a₀ * (b₀ - t) ≤ p (false, false, false) + p (true, true, false) + p (true, true, true) ∧
      (a₀ - s) * b₀ ≤ p (false, false, false) + p (true, false, true) + p (true, true, true) ∧
      (1 - a₀) * (1 - b₀) - (a₁ - s) * (b₁ - t) ≤
        p (true, true, false) + p (true, false, true) + p (false, true, true) + p (true, true, true) := by
  obtain ⟨α, hα, β, hβ, hcuts⟩ := (binary_UC_iff_cuts p hp).1 huc
  obtain ⟨a₀, a₁, s, _, _, hs0, hsa0, hsa1, hsum_a, rfl⟩ := exists_alphaOf_eq hα
  obtain ⟨b₀, b₁, t, _, _, ht0, htb0, htb1, hsum_b, rfl⟩ := exists_betaOf_eq hβ
  refine ⟨a₀, a₁, s, b₀, b₁, t, hs0, hsa0, hsa1, hsum_a, ht0, htb0, htb1, hsum_b, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- cut 203: E₀ = {(0,0),(0,1),(1,1)}, E₁ = univ -> a₀*(1-b₀) ≥ p010
    have h := hcuts {(false, false), (false, true), (true, true)} Finset.univ
    have hE0 : ∀ f : Bool × Bool → ℝ,
        ∑ yz ∈ ({(false, false), (false, true), (true, true)} : Finset (Bool × Bool)), f yz =
          f (false, false) + f (false, true) + f (true, true) := by
      intro f; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
    simp_rw [hE0] at h
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk] at h
    have hEq :
        (a₀ - s) * (b₀ - t) + s * (b₀ - t) + ((a₀ - s) * t + s * t) +
            ((1 - a₀ - a₁ + s) * (b₀ - t) + (a₁ - s) * (b₀ - t) + ((1 - a₀ - a₁ + s) * t + (a₁ - s) * t)) +
          ((1 - a₀ - a₁ + s) * (1 - b₀ - b₁ + t) + (a₁ - s) * (1 - b₀ - b₁ + t) +
            ((1 - a₀ - a₁ + s) * (b₁ - t) + (a₁ - s) * (b₁ - t))) =
        1 - a₀ * (1 - b₀) := by ring
    rw [hEq] at h
    have htot := hp.2
    rw [Fintype.sum_prod_type, Fintype.sum_bool] at htot
    simp only [Fintype.sum_prod_type, Fintype.sum_bool] at htot
    linarith
  · -- cut 202: E₀ = {(0,0),(1,0),(1,1)}, E₁ = univ -> (1-a₀)*b₀ ≥ p001
    have h := hcuts {(false, false), (true, false), (true, true)} Finset.univ
    have hE0 : ∀ f : Bool × Bool → ℝ,
        ∑ yz ∈ ({(false, false), (true, false), (true, true)} : Finset (Bool × Bool)), f yz =
          f (false, false) + f (true, false) + f (true, true) := by
      intro f; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
    simp_rw [hE0] at h
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk] at h
    have hEq :
        (a₀ - s) * (b₀ - t) + s * (b₀ - t) + ((a₀ - s) * t + s * t) +
            ((a₀ - s) * (1 - b₀ - b₁ + t) + s * (1 - b₀ - b₁ + t) + ((a₀ - s) * (b₁ - t) + s * (b₁ - t))) +
          ((1 - a₀ - a₁ + s) * (1 - b₀ - b₁ + t) + (a₁ - s) * (1 - b₀ - b₁ + t) +
            ((1 - a₀ - a₁ + s) * (b₁ - t) + (a₁ - s) * (b₁ - t))) =
        1 - (1 - a₀) * b₀ := by ring
    rw [hEq] at h
    have htot := hp.2
    rw [Fintype.sum_prod_type, Fintype.sum_bool] at htot
    simp only [Fintype.sum_prod_type, Fintype.sum_bool] at htot
    linarith
  · -- cut 195: E₀ = univ, E₁ = {(0,0),(1,0),(0,1)} -> (1-a₁)*(1-b₁) ≥ p111
    have h := hcuts Finset.univ {(false, false), (true, false), (false, true)}
    have hE1 : ∀ f : Bool × Bool → ℝ,
        ∑ yz ∈ ({(false, false), (true, false), (false, true)} : Finset (Bool × Bool)), f yz =
          f (false, false) + f (true, false) + f (false, true) := by
      intro f; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
    simp_rw [hE1] at h
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk] at h
    ring_nf at h
    have htot := hp.2
    rw [Fintype.sum_prod_type, Fintype.sum_bool] at htot
    simp only [Fintype.sum_prod_type, Fintype.sum_bool] at htot
    linarith
  · -- cut 43 (Orbit 15): E₀ = {(0,0)}, E₁ = {(1,0), (1,1)}
    have h := hcuts {(false, false)} {(true, false), (true, true)}
    rw [Finset.sum_singleton, Finset.sum_singleton] at h
    have hE1 : ∀ f : Bool × Bool → ℝ,
        ∑ yz ∈ ({(true, false), (true, true)} : Finset (Bool × Bool)), f yz =
          f (true, false) + f (true, true) := by
      intro f; rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    simp_rw [hE1] at h
    simp only [alphaOf_mk, betaOf_mk] at h
    linarith
  · -- cut 23 (Orbit 15): E₀ = {(0,0)}, E₁ = {(0,1), (1,1)}
    have h := hcuts {(false, false)} {(false, true), (true, true)}
    rw [Finset.sum_singleton, Finset.sum_singleton] at h
    have hE1 : ∀ f : Bool × Bool → ℝ,
        ∑ yz ∈ ({(false, true), (true, true)} : Finset (Bool × Bool)), f yz =
          f (false, true) + f (true, true) := by
      intro f; rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    simp_rw [hE1] at h
    simp only [alphaOf_mk, betaOf_mk] at h
    linarith
  · -- cut 95 (Orbit 17): E₀ = {(1,1)}, E₁ = {(1,0), (0,1), (1,1)}
    have h := hcuts {(true, true)} {(true, false), (false, true), (true, true)}
    rw [Finset.sum_singleton, Finset.sum_singleton] at h
    have hE1 : ∀ f : Bool × Bool → ℝ,
        ∑ yz ∈ ({(true, false), (false, true), (true, true)} : Finset (Bool × Bool)), f yz =
          f (true, false) + f (false, true) + f (true, true) := by
      intro f; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
    simp_rw [hE1] at h
    simp only [alphaOf_mk, betaOf_mk] at h
    linarith

end BinaryCubeAlgebraic

end UCConstraints
