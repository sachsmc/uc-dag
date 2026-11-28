/-
Copyright (c) 2026 Michael C. Sachs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UCConstraints.BinaryCube

/-!
# Algebraic Reduction & Exact Orbit-{1, 7} / Orbit-{1, 15, 17} Constraints on `Bool × Bool × Bool`

This module formalizes the Step 1 & Step 2 algebraic results on `BinCubeDist`:

1. **Exact `(a₀, a₁, b₀, b₁, s, t)` reparameterization** (`alphaOf`, `betaOf`,
   `alphaOf_mem_iff`, `betaOf_mem_iff`, `exists_alphaOf_eq`, `exists_betaOf_eq`):
   splits `α, β ∈ stdSimplex ℝ (Bool → Bool)` into interventional marginals
   `(a₀, a₁, b₀, b₁)` and counterfactual couplings `(s, t)`.
2. **Exact decoupled Orbit-7 cuts (`cut 141` and `cut 143`)** (`uc_orbit7_cut141`,
   `uc_orbit7_cut143`): proves directly from `binary_UC_iff_cuts` that `cut 141`
   eliminates `t` identically and `cut 143` eliminates `s` identically.
3. **Closed-form polynomial constraint `uc_k159_poly`** (from the 5-cut `{1, 7}` IIS
   `{99, 127, 176, 141, 143}`): eliminates all 6 latent parameters `(a₀, a₁, b₀, b₁, s, t)`
   without square roots, yielding an explicit polynomial implication purely in `p`.
4. **Strict incompleteness of `{Orbit 1, Orbit 24}`** (`orbit24_incomplete_for_UC`):
   an explicit rational distribution `pK159` and one pair `(α, β)` satisfying all 8 Orbit-1
   cuts and both Orbit-24 cuts (`CutHolds`, `orbit1Pairs`, `orbit24Pairs`), yet failing
   `InUCModel` by `uc_k159_poly`.
5. **Closed-form `(s, t)`-eliminated Orbit-{1, 15, 17} (`d175`) constraint** (`uc_d175_cuts`).
-/

namespace UCConstraints

section BinaryCubeAlgebraic

/-- Reparameterize `RespZ Bool Bool → ℝ` by interventional marginals `a₀ = P(Z(0)=0)`,
`a₁ = P(Z(1)=0)`, and coupling `s = P(Z(0)=0, Z(1)=0)`. -/
def alphaOf (a₀ a₁ s : ℝ) : RespZ Bool Bool → ℝ := fun rZ =>
  match rZ false, rZ true with
  | false, false => s
  | true,  false => a₁ - s
  | false, true  => a₀ - s
  | true,  true  => 1 - a₀ - a₁ + s

/-- Reparameterize `RespY Bool Bool → ℝ` by interventional marginals `b₀ = P(Y(0)=0)`,
`b₁ = P(Y(1)=0)`, and coupling `t = P(Y(0)=0, Y(1)=0)`. -/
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

/-- **Orbit 7 (`cut 141`)**: `U₀ = {(false, false), (true, false)}` (`Z(0) = false`) and
`U₁ = {(false, false), (true, true)}` (`Y(1) = Z(1)`). Independent of `t`. -/
theorem uc_orbit7_cut141 {p : BinCubeDist} {a₀ a₁ s b₀ b₁ t : ℝ}
    (hcuts : ∀ (U₀ U₁ : Finset (Bool × Bool)),
      ∑ yz₀ ∈ U₀, ∑ yz₁ ∈ U₁,
        alphaOf a₀ a₁ s (mkRespZ yz₀.2 yz₁.2) * betaOf b₀ b₁ t (mkRespY yz₀.1 yz₁.1) ≤
        ∑ yz ∈ U₀, p (false, yz.1, yz.2) + ∑ yz ∈ U₁, p (true, yz.1, yz.2)) :
    s * b₁ + (a₀ - s) * (1 - b₁) ≤
      p (false, false, false) + p (false, true, false) +
      p (true, false, false) + p (true, true, true) := by
  let U₀ : Finset (Bool × Bool) := {(false, false), (true, false)}
  let U₁ : Finset (Bool × Bool) := {(false, false), (true, true)}
  have h := hcuts U₀ U₁
  have hU0 : ∀ (f : Bool × Bool → ℝ), ∑ yz ∈ U₀, f yz = f (false, false) + f (true, false) := by
    intro f; dsimp [U₀]; rw [Finset.sum_insert (by simp), Finset.sum_singleton]
  have hU1 : ∀ (f : Bool × Bool → ℝ), ∑ yz ∈ U₁, f yz = f (false, false) + f (true, true) := by
    intro f; dsimp [U₁]; rw [Finset.sum_insert (by simp), Finset.sum_singleton]
  simp_rw [hU0] at h
  simp_rw [hU1] at h
  simp only [alphaOf_mk, betaOf_mk] at h
  linarith

/-- **Orbit 7 (`cut 143`)**: `U₀ = {(false, false), (false, true)}` (`Y(0) = false`) and
`U₁ = {(false, false), (true, true)}` (`Y(1) = Z(1)`). Independent of `s`. -/
theorem uc_orbit7_cut143 {p : BinCubeDist} {a₀ a₁ s b₀ b₁ t : ℝ}
    (hcuts : ∀ (U₀ U₁ : Finset (Bool × Bool)),
      ∑ yz₀ ∈ U₀, ∑ yz₁ ∈ U₁,
        alphaOf a₀ a₁ s (mkRespZ yz₀.2 yz₁.2) * betaOf b₀ b₁ t (mkRespY yz₀.1 yz₁.1) ≤
        ∑ yz ∈ U₀, p (false, yz.1, yz.2) + ∑ yz ∈ U₁, p (true, yz.1, yz.2)) :
    t * a₁ + (b₀ - t) * (1 - a₁) ≤
      p (false, false, false) + p (false, false, true) +
      p (true, false, false) + p (true, true, true) := by
  let U₀ : Finset (Bool × Bool) := {(false, false), (false, true)}
  let U₁ : Finset (Bool × Bool) := {(false, false), (true, true)}
  have h := hcuts U₀ U₁
  have hU0 : ∀ (f : Bool × Bool → ℝ), ∑ yz ∈ U₀, f yz = f (false, false) + f (false, true) := by
    intro f; dsimp [U₀]; rw [Finset.sum_insert (by simp), Finset.sum_singleton]
  have hU1 : ∀ (f : Bool × Bool → ℝ), ∑ yz ∈ U₁, f yz = f (false, false) + f (true, true) := by
    intro f; dsimp [U₁]; rw [Finset.sum_insert (by simp), Finset.sum_singleton]
  simp_rw [hU0] at h
  simp_rw [hU1] at h
  simp only [alphaOf_mk, betaOf_mk] at h
  linarith

/-- **Orbit 1 (`cut 99`)**: `a₀ * b₀ ≥ p (false, false, false)`. -/
private lemma uc_orbit1_cut99 {p : BinCubeDist} {a₀ a₁ s b₀ b₁ t : ℝ}
    (hp : p ∈ stdSimplex ℝ (Bool × Bool × Bool))
    (hcuts : ∀ (U₀ U₁ : Finset (Bool × Bool)),
      ∑ yz₀ ∈ U₀, ∑ yz₁ ∈ U₁,
        alphaOf a₀ a₁ s (mkRespZ yz₀.2 yz₁.2) * betaOf b₀ b₁ t (mkRespY yz₀.1 yz₁.1) ≤
        ∑ yz ∈ U₀, p (false, yz.1, yz.2) + ∑ yz ∈ U₁, p (true, yz.1, yz.2)) :
    p (false, false, false) ≤ a₀ * b₀ := by
  let U₀ : Finset (Bool × Bool) := {(true, false), (false, true), (true, true)}
  let U₁ : Finset (Bool × Bool) := Finset.univ
  have h := hcuts U₀ U₁
  have hU0_sum : ∀ (f : Bool × Bool → ℝ),
      ∑ yz ∈ U₀, f yz = f (true, false) + f (false, true) + f (true, true) := by
    intro f; dsimp [U₀]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    ring
  have hLHS : (∑ yz₀ ∈ U₀, ∑ yz₁ ∈ U₁,
      alphaOf a₀ a₁ s (mkRespZ yz₀.2 yz₁.2) * betaOf b₀ b₁ t (mkRespY yz₀.1 yz₁.1)) =
      1 - a₀ * b₀ := by
    rw [hU0_sum]
    simp only [U₁, Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk]
    ring
  have hRHS : (∑ yz ∈ U₀, p (false, yz.1, yz.2)) + (∑ yz ∈ U₁, p (true, yz.1, yz.2)) =
      1 - p (false, false, false) := by
    rw [hU0_sum]
    have htot := hp.2
    rw [Fintype.sum_prod_type, Fintype.sum_bool] at htot
    simp only [U₁, Fintype.sum_prod_type, Fintype.sum_bool] at htot ⊢
    linarith
  rw [hLHS, hRHS] at h
  linarith

/-- **Orbit 1 (`cut 127`)**: `p (true, true, false) ≤ a₁ * (1 - b₁)`. -/
private lemma uc_orbit1_cut127 {p : BinCubeDist} {a₀ a₁ s b₀ b₁ t : ℝ}
    (hp : p ∈ stdSimplex ℝ (Bool × Bool × Bool))
    (hcuts : ∀ (U₀ U₁ : Finset (Bool × Bool)),
      ∑ yz₀ ∈ U₀, ∑ yz₁ ∈ U₁,
        alphaOf a₀ a₁ s (mkRespZ yz₀.2 yz₁.2) * betaOf b₀ b₁ t (mkRespY yz₀.1 yz₁.1) ≤
        ∑ yz ∈ U₀, p (false, yz.1, yz.2) + ∑ yz ∈ U₁, p (true, yz.1, yz.2)) :
    p (true, true, false) ≤ a₁ * (1 - b₁) := by
  let U₀ : Finset (Bool × Bool) := Finset.univ
  let U₁ : Finset (Bool × Bool) := {(false, false), (false, true), (true, true)}
  have h := hcuts U₀ U₁
  have hU1_sum : ∀ (f : Bool × Bool → ℝ),
      ∑ yz ∈ U₁, f yz = f (false, false) + f (false, true) + f (true, true) := by
    intro f; dsimp [U₁]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    ring
  have hLHS : (∑ yz₀ ∈ U₀, ∑ yz₁ ∈ U₁,
      alphaOf a₀ a₁ s (mkRespZ yz₀.2 yz₁.2) * betaOf b₀ b₁ t (mkRespY yz₀.1 yz₁.1)) =
      1 - a₁ * (1 - b₁) := by
    simp_rw [hU1_sum]
    simp only [U₀, Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk]
    ring
  have hRHS : (∑ yz ∈ U₀, p (false, yz.1, yz.2)) + (∑ yz ∈ U₁, p (true, yz.1, yz.2)) =
      1 - p (true, true, false) := by
    rw [hU1_sum]
    have htot := hp.2
    rw [Fintype.sum_prod_type, Fintype.sum_bool] at htot
    simp only [U₀, Fintype.sum_prod_type, Fintype.sum_bool] at htot ⊢
    linarith
  rw [hLHS, hRHS] at h
  linarith

/-- **Orbit 1 (`cut 176`)**: `p (true, false, true) ≤ (1 - a₁) * b₁`. -/
private lemma uc_orbit1_cut176 {p : BinCubeDist} {a₀ a₁ s b₀ b₁ t : ℝ}
    (hp : p ∈ stdSimplex ℝ (Bool × Bool × Bool))
    (hcuts : ∀ (U₀ U₁ : Finset (Bool × Bool)),
      ∑ yz₀ ∈ U₀, ∑ yz₁ ∈ U₁,
        alphaOf a₀ a₁ s (mkRespZ yz₀.2 yz₁.2) * betaOf b₀ b₁ t (mkRespY yz₀.1 yz₁.1) ≤
        ∑ yz ∈ U₀, p (false, yz.1, yz.2) + ∑ yz ∈ U₁, p (true, yz.1, yz.2)) :
    p (true, false, true) ≤ (1 - a₁) * b₁ := by
  let U₀ : Finset (Bool × Bool) := Finset.univ
  let U₁ : Finset (Bool × Bool) := {(false, false), (true, false), (true, true)}
  have h := hcuts U₀ U₁
  have hU1_sum : ∀ (f : Bool × Bool → ℝ),
      ∑ yz ∈ U₁, f yz = f (false, false) + f (true, false) + f (true, true) := by
    intro f; dsimp [U₁]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    ring
  have hLHS : (∑ yz₀ ∈ U₀, ∑ yz₁ ∈ U₁,
      alphaOf a₀ a₁ s (mkRespZ yz₀.2 yz₁.2) * betaOf b₀ b₁ t (mkRespY yz₀.1 yz₁.1)) =
      1 - (1 - a₁) * b₁ := by
    simp_rw [hU1_sum]
    simp only [U₀, Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk]
    ring
  have hRHS : (∑ yz ∈ U₀, p (false, yz.1, yz.2)) + (∑ yz ∈ U₁, p (true, yz.1, yz.2)) =
      1 - p (true, false, true) := by
    rw [hU1_sum]
    have htot := hp.2
    rw [Fintype.sum_prod_type, Fintype.sum_bool] at htot
    simp only [U₀, Fintype.sum_prod_type, Fintype.sum_bool] at htot ⊢
    linarith
  rw [hLHS, hRHS] at h
  linarith

/-- **Closed-Form Explicit `p`-Only Polynomial Constraint from `{Orbit 1, Orbit 7}` (`k=159` IIS)**:
Eliminating all 6 latent parameters `(a₀, a₁, b₀, b₁, s, t)` from cuts `{99, 127, 176, 141, 143}`
without square roots gives the exact polynomial implication:
whenever `1/2 < p₁₀₁`, `0 < p₁₁₀`, `U₁₄₁ * (1 - p₁₀₁) < p₁₀₁ * p₁₁₀`, and
`U₁₄₃ * (1 - p₁₀₁) < p₁₀₁ * p₁₁₀`, every distribution in `InUCModel p` satisfies
`p₀₀₀ * p₁₁₀ ≤ U₁₄₁ * U₁₄₃`. -/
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
    rw [ha0', zero_mul] at h127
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
        exact mul_le_mul h1a h127 (le_of_lt hp110_pos) (by linarith [ha₁.2])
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
        mul_le_mul hb1_lb h127 (le_of_lt hp110_pos) hb₁.1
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
    mul_le_mul h99 h127 (le_of_lt hp110_pos) (mul_nonneg ha₀.1 hb₀.1)
  exact le_trans hp_mul hmul_ab

/-- Explicit rational distribution `p_k159`:
`p(0,0,0) = 1/50`, `p(1,1,0) = 1/40`, `p(1,0,1) = 3/5`, `p(0,1,1) = 71/200`, others `0`. -/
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

lemma pK159_evansTheorem42 : EvansTheorem42 pK159 := by
  rw [evansTheorem42_iff_evansSingleCell pK159_mem_stdSimplex]
  intro ξ
  cases ξ
  · refine ⟨1 / 5, by norm_num, 1 / 5, by norm_num, ?_, ?_, ?_, ?_⟩ <;> norm_num [pK159]
  · refine ⟨1 / 5, by norm_num, 4 / 5, by norm_num, ?_, ?_, ?_, ?_⟩ <;> norm_num [pK159]

/-- Explicit `(α, β)` satisfying ALL Orbit-1 (Evans) and Orbit-24 bounds for `pK159`,
showing `{Orbit 1, Orbit 24}` does not catch `pK159`. -/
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

lemma pK159_not_inUCModel : ¬ InUCModel pK159 := by
  intro huc
  have h := uc_k159_poly pK159_mem_stdSimplex huc
    (by norm_num [pK159]) (by norm_num [pK159])
    (by norm_num [pK159]) (by norm_num [pK159])
  norm_num [pK159] at h

/-- The cut inequality of `binary_UC_iff_cuts` at `(α, β)` for one explicit pair `(U₀, U₁)`
(elements of `Bool × Bool` are `(y, z)`). -/
def CutHolds (p : BinCubeDist) (α : RespZ Bool Bool → ℝ) (β : RespY Bool Bool → ℝ)
    (U₀ U₁ : Finset (Bool × Bool)) : Prop :=
  ∑ yz₀ ∈ U₀, ∑ yz₁ ∈ U₁, α (mkRespZ yz₀.2 yz₁.2) * β (mkRespY yz₀.1 yz₁.1) ≤
    ∑ yz ∈ U₀, p (false, yz.1, yz.2) + ∑ yz ∈ U₁, p (true, yz.1, yz.2)

/-- The 8 Orbit-1 cuts (Evans single-cell bounds): `(univ \ {(y, z)}, univ)` for `X = 0` and
`(univ, univ \ {(y, z)})` for `X = 1`. These are exactly the Orbit-1 rows of
`uc_build_cuts()` in `r-pkg/R/uc_binary_exact.R` (checked by the R test suite). -/
def orbit1Pairs : List (Finset (Bool × Bool) × Finset (Bool × Bool)) :=
  [({(false, true), (true, false), (true, true)}, Finset.univ),
   ({(false, false), (true, false), (true, true)}, Finset.univ),
   ({(false, false), (false, true), (true, true)}, Finset.univ),
   ({(false, false), (false, true), (true, false)}, Finset.univ),
   (Finset.univ, {(false, true), (true, false), (true, true)}),
   (Finset.univ, {(false, false), (true, false), (true, true)}),
   (Finset.univ, {(false, false), (false, true), (true, true)}),
   (Finset.univ, {(false, false), (false, true), (true, false)})]

/-- The 2 Orbit-24 cuts: `U₀ = U₁ = {y = z}` and `U₀ = U₁ = {y ≠ z}` (the Orbit-24 rows of
`uc_build_cuts()`). -/
def orbit24Pairs : List (Finset (Bool × Bool) × Finset (Bool × Bool)) :=
  [({(false, false), (true, true)}, {(false, false), (true, true)}),
   ({(false, true), (true, false)}, {(false, true), (true, false)})]

/-- **Strict Incompleteness of `{Orbit 1 (Evans), Orbit 24}`**:
there is a distribution (`pK159`) and a single pair `(α, β)` satisfying all 8 Orbit-1 cuts and
both Orbit-24 cuts, yet the distribution is not in `InUCModel` (it violates the
`{Orbit 1, Orbit 7}` polynomial constraint `uc_k159_poly`). -/
theorem orbit24_incomplete_for_UC :
    ∃ p ∈ stdSimplex ℝ (Bool × Bool × Bool),
      (∃ α ∈ stdSimplex ℝ (RespZ Bool Bool), ∃ β ∈ stdSimplex ℝ (RespY Bool Bool),
        ∀ U ∈ orbit1Pairs ++ orbit24Pairs, CutHolds p α β U.1 U.2) ∧
      ¬ InUCModel p := by
  refine ⟨pK159, pK159_mem_stdSimplex,
    ⟨alphaOf (1 / 5) (1 / 5) (1 / 5), (alphaOf_mem_iff _ _ _).2 (by norm_num),
     betaOf (1 / 5) (4 / 5) 0, (betaOf_mem_iff _ _ _).2 (by norm_num), ?_⟩,
    pK159_not_inUCModel⟩
  intro U hU
  simp only [orbit1Pairs, orbit24Pairs, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hU
  rcases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [CutHolds, Finset.sum_insert, Fintype.sum_prod_type, pK159] <;>
    norm_num

/-- **Orbit-{1, 15, 17} (`d175`) Eliminated Necessary Condition**:
For every `p ∈ stdSimplex ℝ (Bool × Bool × Bool)` in `InUCModel p`, there exist
interventional marginals `(a₀, a₁, b₀, b₁)` and couplings `(s, t)` satisfying all three
Orbit-{15, 17} cuts `{43, 23, 95}` alongside the Evans bounds. -/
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
  · -- cut 203: U₀ = {(0,0),(0,1),(1,1)}, U₁ = univ -> a₀*(1-b₀) ≥ p010
    have h := hcuts {(false, false), (false, true), (true, true)} Finset.univ
    have hU0 : ∀ f : Bool × Bool → ℝ,
        ∑ yz ∈ ({(false, false), (false, true), (true, true)} : Finset (Bool × Bool)), f yz =
          f (false, false) + f (false, true) + f (true, true) := by
      intro f; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
    simp_rw [hU0] at h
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
  · -- cut 202: U₀ = {(0,0),(1,0),(1,1)}, U₁ = univ -> (1-a₀)*b₀ ≥ p001
    have h := hcuts {(false, false), (true, false), (true, true)} Finset.univ
    have hU0 : ∀ f : Bool × Bool → ℝ,
        ∑ yz ∈ ({(false, false), (true, false), (true, true)} : Finset (Bool × Bool)), f yz =
          f (false, false) + f (true, false) + f (true, true) := by
      intro f; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
    simp_rw [hU0] at h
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
  · -- cut 195: U₀ = univ, U₁ = {(0,0),(1,0),(0,1)} -> (1-a₁)*(1-b₁) ≥ p111
    have h := hcuts Finset.univ {(false, false), (true, false), (false, true)}
    have hU1 : ∀ f : Bool × Bool → ℝ,
        ∑ yz ∈ ({(false, false), (true, false), (false, true)} : Finset (Bool × Bool)), f yz =
          f (false, false) + f (true, false) + f (false, true) := by
      intro f; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
    simp_rw [hU1] at h
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk] at h
    ring_nf at h
    have htot := hp.2
    rw [Fintype.sum_prod_type, Fintype.sum_bool] at htot
    simp only [Fintype.sum_prod_type, Fintype.sum_bool] at htot
    linarith
  · -- cut 43 (Orbit 15): U₀ = {(0,0)}, U₁ = {(1,0), (1,1)}
    have h := hcuts {(false, false)} {(true, false), (true, true)}
    rw [Finset.sum_singleton, Finset.sum_singleton] at h
    have hU1 : ∀ f : Bool × Bool → ℝ,
        ∑ yz ∈ ({(true, false), (true, true)} : Finset (Bool × Bool)), f yz =
          f (true, false) + f (true, true) := by
      intro f; rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    simp_rw [hU1] at h
    simp only [alphaOf_mk, betaOf_mk] at h
    linarith
  · -- cut 23 (Orbit 15): U₀ = {(0,0)}, U₁ = {(0,1), (1,1)}
    have h := hcuts {(false, false)} {(false, true), (true, true)}
    rw [Finset.sum_singleton, Finset.sum_singleton] at h
    have hU1 : ∀ f : Bool × Bool → ℝ,
        ∑ yz ∈ ({(false, true), (true, true)} : Finset (Bool × Bool)), f yz =
          f (false, true) + f (true, true) := by
      intro f; rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    simp_rw [hU1] at h
    simp only [alphaOf_mk, betaOf_mk] at h
    linarith
  · -- cut 95 (Orbit 17): U₀ = {(1,1)}, U₁ = {(1,0), (0,1), (1,1)}
    have h := hcuts {(true, true)} {(true, false), (false, true), (true, true)}
    rw [Finset.sum_singleton, Finset.sum_singleton] at h
    have hU1 : ∀ f : Bool × Bool → ℝ,
        ∑ yz ∈ ({(true, false), (false, true), (true, true)} : Finset (Bool × Bool)), f yz =
          f (true, false) + f (false, true) + f (true, true) := by
      intro f; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
    simp_rw [hU1] at h
    simp only [alphaOf_mk, betaOf_mk] at h
    linarith

end BinaryCubeAlgebraic

end UCConstraints
