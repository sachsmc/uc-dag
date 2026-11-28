/-
Copyright (c) 2026 Michael C. Sachs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UCConstraints.BinaryCuts

/-!
# Binary `(Bool × Bool × Bool)` Specialization: Evans Compatibility,
# Cross-Ratio Law, Incompleteness of Evans Theorem 4.2, and Non-Convexity

This module specializes `binary_UC_iff_cuts` to `ValX = Bool, ValY = Bool, ValZ = Bool`
and formalizes the core theoretical findings from the polyhedral/algebraic analysis:

1. **Evans (2012) Theorem 4.2 equivalence** (`evansTheorem42_iff_evansSingleCell`,
   `inUCModel_implies_evansTheorem42`): for binary `(X, Y, Z)`, Evans's `P*`
   compatibility condition (`∃ P*` with `P*(ξ, y, z) = p(ξ, y, z)` and `Y ⊥⊥ Z [P*]`)
   is exact equivalent to the 8 single-cell bounds (`Orbit 1`).
2. **Orbit 24 diagonal bound** (`uc_orbit24_diag_le`): derived cleanly from
   `binary_UC_iff_cuts` by instantiating `U₀ = U₁ = {(false, false), (true, true)}`.
3. **Exact anti-diagonal 4-cell cross-ratio law** (`antidiag_face_cross_ratio`):
   whenever `p ∈ stdSimplex ℝ (Bool × Bool × Bool)` lies in `InUCModel p` on the face
   `p(0,0,0) = p(1,0,0) = p(0,1,1) = p(1,1,1) = 0` with strictly positive anti-diagonal
   cells `a = p(0,1,0)`, `b = p(0,0,1)`, `c = p(1,1,0)`, `d = p(1,0,1)`, it obeys
   `a * b = c * d`.
4. **Strict incompleteness of Evans Theorem 4.2** (`evansTheorem42_incomplete_for_UC`)
   via `p4050 = (0, 0, 2/5, 1/20, 1/20, 1/2, 0, 0)` and **non-convexity** of the binary
   UC marginal model (`ucModel_not_convex`).
-/

namespace UCConstraints

section BinaryCube

/-- Standard parameterization of `Bool × Bool × Bool` marginal distributions. -/
abbrev BinCubeDist := Bool × Bool × Bool → ℝ

/-- Evans (2012) Theorem 4.2 / Corollary 4.3 compatibility condition for binary `(X, Y, Z)`,
as applied to the UC model in Evans (2012), Section 5 (Proposition 3.1 there is the analogous
condition for the IV model):
for each `ξ : Bool`, there exists a probability distribution `pStar` on `Bool × Bool × Bool`
matching `p (ξ, y, z)` for all `y, z : Bool` under which `Y ⊥⊥ Z [pStar]`. -/
def EvansTheorem42 (p : BinCubeDist) : Prop :=
  ∀ ξ : Bool, ∃ pStar ∈ stdSimplex ℝ (Bool × Bool × Bool),
    (∀ y z : Bool, pStar (ξ, y, z) = p (ξ, y, z)) ∧
    (∀ y z : Bool,
      (∑ x : Bool, pStar (x, y, z)) =
        (∑ x : Bool, ∑ z' : Bool, pStar (x, y, z')) *
        (∑ x : Bool, ∑ y' : Bool, pStar (x, y', z)))

/-- Explicit single-cell (Orbit 1) formulation of Evans compatibility for binary `(X, Y, Z)`. -/
def EvansSingleCell (p : BinCubeDist) : Prop :=
  ∀ ξ : Bool, ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1,
    p (ξ, false, false) ≤ a * b ∧
    p (ξ, false, true) ≤ (1 - a) * b ∧
    p (ξ, true, false) ≤ a * (1 - b) ∧
    p (ξ, true, true) ≤ (1 - a) * (1 - b)

private lemma sum_bool_pair (f : Bool × Bool → ℝ) :
    ∑ yz : Bool × Bool, f yz =
      f (false, false) + f (false, true) + f (true, false) + f (true, true) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  ring

lemma sum_bool_triple (f : Bool × Bool × Bool → ℝ) :
    ∑ xyz : Bool × Bool × Bool, f xyz =
      f (false, false, false) + f (false, false, true) +
      f (false, true, false) + f (false, true, true) +
      f (true, false, false) + f (true, false, true) +
      f (true, true, false) + f (true, true, true) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp_rw [sum_bool_pair]
  ring

/-- Equivalence between Evans's `P*` factorization condition (`EvansTheorem42`)
and the 8 single-cell bounds (`EvansSingleCell`). -/
theorem evansTheorem42_iff_evansSingleCell {p : BinCubeDist}
    (hp : p ∈ stdSimplex ℝ (Bool × Bool × Bool)) :
    EvansTheorem42 p ↔ EvansSingleCell p := by
  constructor
  · intro h ξ
    obtain ⟨pStar, hpStar, hmatch, hindep⟩ := h ξ
    let a : ℝ := ∑ x : Bool, ∑ y' : Bool, pStar (x, y', false)
    let b : ℝ := ∑ x : Bool, ∑ z' : Bool, pStar (x, false, z')
    have hsum1 : ∑ xyz : Bool × Bool × Bool, pStar xyz = 1 := hpStar.2
    have ha0 : 0 ≤ a :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y' _ => hpStar.1 (x, y', false)
    have hb0 : 0 ≤ b :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z' _ => hpStar.1 (x, false, z')
    have ha1 : a ≤ 1 := by
      have ha_compl : 0 ≤ ∑ x : Bool, ∑ y' : Bool, pStar (x, y', true) :=
        Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y' _ => hpStar.1 (x, y', true)
      have htot : (∑ x : Bool, ∑ y' : Bool, pStar (x, y', false)) +
          (∑ x : Bool, ∑ y' : Bool, pStar (x, y', true)) = 1 := by
        simp_rw [Fintype.sum_bool]
        rw [← hsum1, sum_bool_triple]
        ring
      change a + _ = 1 at htot
      linarith
    have hb1 : b ≤ 1 := by
      have hb_compl : 0 ≤ ∑ x : Bool, ∑ z' : Bool, pStar (x, true, z') :=
        Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z' _ => hpStar.1 (x, true, z')
      have htot : (∑ x : Bool, ∑ z' : Bool, pStar (x, false, z')) +
          (∑ x : Bool, ∑ z' : Bool, pStar (x, true, z')) = 1 := by
        simp_rw [Fintype.sum_bool]
        rw [← hsum1, sum_bool_triple]
        ring
      change b + _ = 1 at htot
      linarith
    have ha_true : (∑ x : Bool, ∑ y' : Bool, pStar (x, y', true)) = 1 - a := by
      have htot : (∑ x : Bool, ∑ y' : Bool, pStar (x, y', false)) +
          (∑ x : Bool, ∑ y' : Bool, pStar (x, y', true)) = 1 := by
        simp_rw [Fintype.sum_bool]
        rw [← hsum1, sum_bool_triple]
        ring
      change a + _ = 1 at htot
      linarith
    have hb_true : (∑ x : Bool, ∑ z' : Bool, pStar (x, true, z')) = 1 - b := by
      have htot : (∑ x : Bool, ∑ z' : Bool, pStar (x, false, z')) +
          (∑ x : Bool, ∑ z' : Bool, pStar (x, true, z')) = 1 := by
        simp_rw [Fintype.sum_bool]
        rw [← hsum1, sum_bool_triple]
        ring
      change b + _ = 1 at htot
      linarith
    have hle : ∀ y z : Bool, p (ξ, y, z) ≤ ∑ x : Bool, pStar (x, y, z) := by
      intro y z
      rw [← hmatch y z, Fintype.sum_bool]
      cases ξ
      · linarith [hpStar.1 (true, y, z)]
      · linarith [hpStar.1 (false, y, z)]
    refine ⟨a, ⟨ha0, ha1⟩, b, ⟨hb0, hb1⟩, ?_, ?_, ?_, ?_⟩
    · have h00 := hle false false
      rw [hindep false false] at h00
      simpa [a, b, mul_comm] using h00
    · have h01 := hle false true
      rw [hindep false true, ha_true] at h01
      simpa [b, mul_comm] using h01
    · have h10 := hle true false
      rw [hindep true false, hb_true] at h10
      simpa [a, mul_comm] using h10
    · have h11 := hle true true
      rw [hindep true true, ha_true, hb_true] at h11
      simpa [mul_comm] using h11
  · intro h ξ
    obtain ⟨a, ha, b, hb, h00, h01, h10, h11⟩ := h ξ
    let pz : Bool → ℝ := fun z => if z then 1 - a else a
    let py : Bool → ℝ := fun y => if y then 1 - b else b
    let pStar : BinCubeDist := fun xyz =>
      if xyz.1 = ξ then p (ξ, xyz.2.1, xyz.2.2)
      else py xyz.2.1 * pz xyz.2.2 - p (ξ, xyz.2.1, xyz.2.2)
    have hcell : ∀ y z : Bool, p (ξ, y, z) ≤ py y * pz z := by
      intro y z
      cases y <;> cases z <;> simp [py, pz] <;> linarith
    have hpStar_nonneg : ∀ xyz, 0 ≤ pStar xyz := by
      intro ⟨x, y, z⟩
      dsimp [pStar]
      split_ifs
      · exact hp.1 (ξ, y, z)
      · exact sub_nonneg.2 (hcell y z)
    have hsum_pair : ∀ y z : Bool, (∑ x : Bool, pStar (x, y, z)) = py y * pz z := by
      intro y z
      rw [Fintype.sum_bool]
      cases ξ <;> simp [pStar]
    have hsum_pStar : ∑ xyz : Bool × Bool × Bool, pStar xyz = 1 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hprod_sum : (∑ yz : Bool × Bool, ∑ x : Bool, pStar (x, yz.1, yz.2)) =
          ∑ yz : Bool × Bool, py yz.1 * pz yz.2 :=
        Finset.sum_congr rfl fun yz _ => hsum_pair yz.1 yz.2
      rw [hprod_sum, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool]
      simp only [py, pz, Bool.false_eq_true, ↓reduceIte]
      ring
    refine ⟨pStar, ⟨hpStar_nonneg, hsum_pStar⟩, ?_, ?_⟩
    · intro y z; simp [pStar]
    · intro y z
      rw [hsum_pair y z]
      have hy : (∑ x : Bool, ∑ z' : Bool, pStar (x, y, z')) = py y := by
        rw [Finset.sum_comm]
        have heq : (∑ z' : Bool, ∑ x : Bool, pStar (x, y, z')) = ∑ z' : Bool, py y * pz z' :=
          Finset.sum_congr rfl fun z' _ => hsum_pair y z'
        rw [heq, Fintype.sum_bool]
        simp [pz]
        ring
      have hz : (∑ x : Bool, ∑ y' : Bool, pStar (x, y', z)) = pz z := by
        rw [Finset.sum_comm]
        have heq : (∑ y' : Bool, ∑ x : Bool, pStar (x, y', z)) = ∑ y' : Bool, py y' * pz z :=
          Finset.sum_congr rfl fun y' _ => hsum_pair y' z
        rw [heq, Fintype.sum_bool]
        simp [py]
        ring
      rw [hy, hz]

/-- Every distribution in `InUCModel` satisfies `EvansSingleCell` (and hence `EvansTheorem42`),
witnessed by the interventional marginals `a = P(Z(ξ)=false)` and `b = P(Y(ξ)=false)`. -/
theorem inUCModel_implies_evansSingleCell {p : BinCubeDist}
    (hp : p ∈ stdSimplex ℝ (Bool × Bool × Bool)) (huc : InUCModel p) :
    EvansSingleCell p := by
  rcases (inUCModel_iff_inUCBilinear).1 huc with ⟨α, hα, β, hβ, q, hq, rfl⟩
  intro ξ
  let a : ℝ := ∑ rZ : RespZ Bool Bool, if rZ ξ = false then α rZ else 0
  let b : ℝ := ∑ rY : RespY Bool Bool, if rY ξ = false then β rY else 0
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun rZ _ => by split_ifs <;> [exact hα.1 rZ; exact le_rfl]
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun rY _ => by split_ifs <;> [exact hβ.1 rY; exact le_rfl]
  have ha_compl : (∑ rZ : RespZ Bool Bool, if rZ ξ = true then α rZ else 0) = 1 - a := by
    have hsplit : (∑ rZ : RespZ Bool Bool, if rZ ξ = false then α rZ else 0) +
        (∑ rZ : RespZ Bool Bool, if rZ ξ = true then α rZ else 0) = ∑ rZ, α rZ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun rZ _ => ?_
      cases hrz : rZ ξ <;> simp
    linarith [hα.2]
  have hb_compl : (∑ rY : RespY Bool Bool, if rY ξ = true then β rY else 0) = 1 - b := by
    have hsplit : (∑ rY : RespY Bool Bool, if rY ξ = false then β rY else 0) +
        (∑ rY : RespY Bool Bool, if rY ξ = true then β rY else 0) = ∑ rY, β rY := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun rY _ => ?_
      cases hry : rY ξ <;> simp
    linarith [hβ.2]
  have ha1 : a ≤ 1 := by
    have hnn : 0 ≤ ∑ rZ : RespZ Bool Bool, if rZ ξ = true then α rZ else 0 :=
      Finset.sum_nonneg fun rZ _ => by split_ifs <;> [exact hα.1 rZ; exact le_rfl]
    linarith
  have hb1 : b ≤ 1 := by
    have hnn : 0 ≤ ∑ rY : RespY Bool Bool, if rY ξ = true then β rY else 0 :=
      Finset.sum_nonneg fun rY _ => by split_ifs <;> [exact hβ.1 rY; exact le_rfl]
    linarith
  have hbound : ∀ y z : Bool,
      ucForward α β q (ξ, y, z) ≤
        (∑ rZ : RespZ Bool Bool, if rZ ξ = z then α rZ else 0) *
        (∑ rY : RespY Bool Bool, if rY ξ = y then β rY else 0) := by
    intro y z
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    dsimp [ucForward]
    refine Finset.sum_le_sum fun rZ _ => Finset.sum_le_sum fun rY _ => ?_
    by_cases hz : rZ ξ = z <;> by_cases hy : rY ξ = y
    · simp only [hz, hy, and_self, ↓reduceIte]
      have hqle : q (rZ, rY) ξ ≤ 1 := by
        have hsum := (hq (rZ, rY)).2
        rw [Fintype.sum_bool] at hsum
        cases ξ <;> linarith [(hq (rZ, rY)).1 false, (hq (rZ, rY)).1 true]
      nlinarith [mul_nonneg (hα.1 rZ) (hβ.1 rY)]
    · simp [hz, hy]
    · simp [hz, hy]
    · simp [hz, hy]
  refine ⟨a, ⟨ha0, ha1⟩, b, ⟨hb0, hb1⟩, ?_, ?_, ?_, ?_⟩
  · simpa [a, b] using hbound false false
  · simpa [b, ha_compl] using hbound false true
  · simpa [a, hb_compl] using hbound true false
  · simpa [ha_compl, hb_compl] using hbound true true

theorem inUCModel_implies_evansTheorem42 {p : BinCubeDist}
    (hp : p ∈ stdSimplex ℝ (Bool × Bool × Bool)) (huc : InUCModel p) :
    EvansTheorem42 p :=
  (evansTheorem42_iff_evansSingleCell hp).2 (inUCModel_implies_evansSingleCell hp huc)

/-- **Orbit 24 Diagonal Inequality** extracted from `binary_UC_iff_cuts` via
`U₀ = U₁ = {(false, false), (true, true)}`. -/
theorem uc_orbit24_diag_le {p : BinCubeDist} {α : RespZ Bool Bool → ℝ} {β : RespY Bool Bool → ℝ}
    (hcuts : ∀ (U₀ U₁ : Finset (Bool × Bool)),
      ∑ yz₀ ∈ U₀, ∑ yz₁ ∈ U₁, α (mkRespZ yz₀.2 yz₁.2) * β (mkRespY yz₀.1 yz₁.1) ≤
        ∑ yz ∈ U₀, p (false, yz.1, yz.2) + ∑ yz ∈ U₁, p (true, yz.1, yz.2)) :
    (∑ r : Bool → Bool, α r * β r) ≤
      p (false, false, false) + p (false, true, true) +
      p (true, false, false) + p (true, true, true) := by
  let U : Finset (Bool × Bool) := {(false, false), (true, true)}
  have h := hcuts U U
  have hne : ((false, false) : Bool × Bool) ≠ (true, true) := by decide
  have hU_sum : ∀ (f : Bool × Bool → ℝ), ∑ yz ∈ U, f yz = f (false, false) + f (true, true) := by
    intro f
    dsimp [U]
    rw [Finset.sum_insert (by simp), Finset.sum_singleton]
  have hLHS : (∑ yz₀ ∈ U, ∑ yz₁ ∈ U, α (mkRespZ yz₀.2 yz₁.2) * β (mkRespY yz₀.1 yz₁.1)) =
      ∑ r : Bool → Bool, α r * β r := by
    rw [hU_sum]
    simp_rw [hU_sum]
    rw [← Equiv.sum_comp respZEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_bool, Fintype.sum_bool]
    simp only [respZEquiv, Equiv.coe_fn_symm_mk]
    have heq_mk : ∀ a b : Bool, mkRespZ a b = mkRespY a b := fun _ _ => rfl
    simp_rw [heq_mk]
    ring
  have hRHS : (∑ yz ∈ U, p (false, yz.1, yz.2)) + (∑ yz ∈ U, p (true, yz.1, yz.2)) =
      p (false, false, false) + p (false, true, true) +
      p (true, false, false) + p (true, true, true) := by
    rw [hU_sum, hU_sum]
    ring
  linarith

/-- Helper: on the anti-diagonal face `p000 = p100 = p011 = p111 = 0`, any bilinear realization
satisfies `α r * β r = 0` for all `r : Bool → Bool`. -/
private lemma antidiag_diag_prod_zero {p : BinCubeDist}
    (h000 : p (false, false, false) = 0) (h100 : p (true, false, false) = 0)
    (h011 : p (false, true, true) = 0) (h111 : p (true, true, true) = 0)
    {α : RespZ Bool Bool → ℝ} {β : RespY Bool Bool → ℝ}
    (hα : α ∈ stdSimplex ℝ (RespZ Bool Bool)) (hβ : β ∈ stdSimplex ℝ (RespY Bool Bool))
    (hcuts : ∀ (U₀ U₁ : Finset (Bool × Bool)),
      ∑ yz₀ ∈ U₀, ∑ yz₁ ∈ U₁, α (mkRespZ yz₀.2 yz₁.2) * β (mkRespY yz₀.1 yz₁.1) ≤
        ∑ yz ∈ U₀, p (false, yz.1, yz.2) + ∑ yz ∈ U₁, p (true, yz.1, yz.2)) :
    ∀ r : Bool → Bool, α r * β r = 0 := by
  have hsum := uc_orbit24_diag_le hcuts
  rw [h000, h011, h100, h111] at hsum
  have hle0 : ∑ r : Bool → Bool, α r * β r ≤ 0 := by linarith
  have hge0 : ∀ r ∈ (Finset.univ : Finset (Bool → Bool)), 0 ≤ α r * β r :=
    fun r _ => mul_nonneg (hα.1 r) (hβ.1 r)
  have heq0 : ∑ r : Bool → Bool, α r * β r = 0 :=
    le_antisymm hle0 (Finset.sum_nonneg hge0)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hge0).1 heq0
  intro r
  exact hall r (Finset.mem_univ r)

/-- Helper: single-cell lower bounds on the anti-diagonal 4 cells from `binary_UC_iff_cuts`
(or directly from `ucForward`). -/
private lemma antidiag_evans_bounds {p : BinCubeDist}
    {α : RespZ Bool Bool → ℝ} {β : RespY Bool Bool → ℝ}
    {q : RespZ Bool Bool × RespY Bool Bool → Bool → ℝ}
    (hα : α ∈ stdSimplex ℝ (RespZ Bool Bool)) (hβ : β ∈ stdSimplex ℝ (RespY Bool Bool))
    (hq : ∀ r, q r ∈ stdSimplex ℝ Bool) (hp_eq : p = ucForward α β q) :
    let a0 := α (mkRespZ false false) + α (mkRespZ false true)
    let a1 := α (mkRespZ false false) + α (mkRespZ true false)
    let b0 := β (mkRespY false false) + β (mkRespY false true)
    let b1 := β (mkRespY false false) + β (mkRespY true false)
    p (false, true, false) ≤ a0 * (1 - b0) ∧
    p (false, false, true) ≤ (1 - a0) * b0 ∧
    p (true, true, false) ≤ a1 * (1 - b1) ∧
    p (true, false, true) ≤ (1 - a1) * b1 := by
  have hsumα : α (mkRespZ false false) + α (mkRespZ false true) +
      α (mkRespZ true false) + α (mkRespZ true true) = 1 := by
    have h := hα.2
    rw [← Equiv.sum_comp respZEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_bool, Fintype.sum_bool] at h
    simp only [respZEquiv, Equiv.coe_fn_symm_mk] at h
    linarith
  have hsumβ : β (mkRespY false false) + β (mkRespY false true) +
      β (mkRespY true false) + β (mkRespY true true) = 1 := by
    have h := hβ.2
    rw [← Equiv.sum_comp respYEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_bool, Fintype.sum_bool] at h
    simp only [respYEquiv, Equiv.coe_fn_symm_mk] at h
    linarith
  have hcell : ∀ x y z : Bool,
      p (x, y, z) ≤
        (∑ rZ : RespZ Bool Bool, if rZ x = z then α rZ else 0) *
        (∑ rY : RespY Bool Bool, if rY x = y then β rY else 0) := by
    intro x y z
    rw [hp_eq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    dsimp [ucForward]
    refine Finset.sum_le_sum fun rZ _ => Finset.sum_le_sum fun rY _ => ?_
    by_cases hz : rZ x = z <;> by_cases hy : rY x = y
    · simp only [hz, hy, and_self, ↓reduceIte]
      have hqle : q (rZ, rY) x ≤ 1 := by
        have hs := (hq (rZ, rY)).2
        rw [Fintype.sum_bool] at hs
        cases x <;> linarith [(hq (rZ, rY)).1 false, (hq (rZ, rY)).1 true]
      nlinarith [mul_nonneg (hα.1 rZ) (hβ.1 rY)]
    · simp [hz, hy]
    · simp [hz, hy]
    · simp [hz, hy]
  have hz_eval : ∀ (x z : Bool),
      (∑ rZ : RespZ Bool Bool, if rZ x = z then α rZ else 0) =
        ∑ z₀ : Bool, ∑ z₁ : Bool,
          if (if x then z₁ else z₀) = z then α (mkRespZ z₀ z₁) else 0 := by
    intro x z
    rw [← Equiv.sum_comp respZEquiv.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z₀ _ => Finset.sum_congr rfl fun z₁ _ => ?_
    cases x <;> simp [respZEquiv]
  have hy_eval : ∀ (x y : Bool),
      (∑ rY : RespY Bool Bool, if rY x = y then β rY else 0) =
        ∑ y₀ : Bool, ∑ y₁ : Bool,
          if (if x then y₁ else y₀) = y then β (mkRespY y₀ y₁) else 0 := by
    intro x y
    rw [← Equiv.sum_comp respYEquiv.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y₀ _ => Finset.sum_congr rfl fun y₁ _ => ?_
    cases x <;> simp [respYEquiv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hcell false true false
    rw [hz_eval, hy_eval] at h
    simp only [Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      add_zero, zero_add] at h
    have hsum1 : β (mkRespY true false) + β (mkRespY true true) =
        1 - (β (mkRespY false false) + β (mkRespY false true)) := by linarith
    calc p (false, true, false)
        ≤ (α (mkRespZ false true) + α (mkRespZ false false)) *
            (β (mkRespY true true) + β (mkRespY true false)) := h
      _ = (α (mkRespZ false false) + α (mkRespZ false true)) *
            (1 - (β (mkRespY false false) + β (mkRespY false true))) := by
          rw [add_comm (β (mkRespY true true)) _, hsum1]; ring
  · have h := hcell false false true
    rw [hz_eval, hy_eval] at h
    simp only [Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      add_zero, zero_add] at h
    have hsum1 : α (mkRespZ true true) + α (mkRespZ true false) =
        1 - (α (mkRespZ false false) + α (mkRespZ false true)) := by linarith
    calc p (false, false, true)
        ≤ (α (mkRespZ true true) + α (mkRespZ true false)) *
            (β (mkRespY false true) + β (mkRespY false false)) := h
      _ = (1 - (α (mkRespZ false false) + α (mkRespZ false true))) *
            (β (mkRespY false false) + β (mkRespY false true)) := by
          rw [hsum1]; ring
  · have h := hcell true true false
    rw [hz_eval, hy_eval] at h
    simp only [Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      add_zero, zero_add] at h
    have hsum1 : β (mkRespY false true) + β (mkRespY true true) =
        1 - (β (mkRespY false false) + β (mkRespY true false)) := by linarith
    calc p (true, true, false)
        ≤ (α (mkRespZ true false) + α (mkRespZ false false)) *
            (β (mkRespY true true) + β (mkRespY false true)) := h
      _ = (α (mkRespZ false false) + α (mkRespZ true false)) *
            (1 - (β (mkRespY false false) + β (mkRespY true false))) := by
          rw [add_comm (β (mkRespY true true)) _, hsum1]; ring
  · have h := hcell true false true
    rw [hz_eval, hy_eval] at h
    simp only [Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      add_zero, zero_add] at h
    have hsum1 : α (mkRespZ true true) + α (mkRespZ false true) =
        1 - (α (mkRespZ false false) + α (mkRespZ true false)) := by linarith
    calc p (true, false, true)
        ≤ (α (mkRespZ true true) + α (mkRespZ false true)) *
            (β (mkRespY true false) + β (mkRespY false false)) := h
      _ = (1 - (α (mkRespZ false false) + α (mkRespZ true false))) *
            (β (mkRespY false false) + β (mkRespY true false)) := by
          rw [hsum1]; ring

/-- **Exact Anti-Diagonal Cross-Ratio Identity**:
On the 4-cell anti-diagonal face `p(0,0,0) = p(1,0,0) = p(0,1,1) = p(1,1,1) = 0`,
every distribution in `InUCModel p` with strictly positive entries on the 4 remaining cells
(`a = p(0,1,0)`, `b = p(0,0,1)`, `c = p(1,1,0)`, `d = p(1,0,1)`) satisfies the
exact nonlinear cross-ratio identity `a * b = c * d`. -/
theorem antidiag_face_cross_ratio {p : BinCubeDist}
    (hp : p ∈ stdSimplex ℝ (Bool × Bool × Bool))
    (h000 : p (false, false, false) = 0) (h100 : p (true, false, false) = 0)
    (h011 : p (false, true, true) = 0) (h111 : p (true, true, true) = 0)
    (ha_pos : 0 < p (false, true, false)) (hb_pos : 0 < p (false, false, true))
    (hc_pos : 0 < p (true, true, false)) (hd_pos : 0 < p (true, false, true))
    (huc : InUCModel p) :
    p (false, true, false) * p (false, false, true) =
      p (true, true, false) * p (true, false, true) := by
  rcases (inUCModel_iff_inUCBilinear).1 huc with ⟨α, hα, β, hβ, q, hq, hp_eq⟩
  have hdiag_le : ∀ (r : Bool → Bool) (x : Bool),
      α r * β r * q (r, r) x ≤ p (x, r x, r x) := by
    intro r x
    rw [hp_eq]
    dsimp [ucForward]
    have hsingle : (if r x = r x ∧ r x = r x then α r * β r * q (r, r) x else 0) ≤
        ∑ rY : RespY Bool Bool,
          if r x = r x ∧ rY x = r x then α r * β rY * q (r, rY) x else 0 := by
      refine Finset.single_le_sum
        (f := fun rY => if r x = r x ∧ rY x = r x then α r * β rY * q (r, rY) x else 0)
        (fun rY _ => ?_) (Finset.mem_univ r)
      split_ifs
      · exact mul_nonneg (mul_nonneg (hα.1 r) (hβ.1 rY)) ((hq (r, rY)).1 x)
      · exact le_rfl
    have hdouble : (∑ rY : RespY Bool Bool,
          if r x = r x ∧ rY x = r x then α r * β rY * q (r, rY) x else 0) ≤
        ∑ rZ : RespZ Bool Bool, ∑ rY : RespZ Bool Bool,
          if rZ x = r x ∧ rY x = r x then α rZ * β rY * q (rZ, rY) x else 0 := by
      refine Finset.single_le_sum
        (f := fun rZ => ∑ rY : RespY Bool Bool,
          if rZ x = r x ∧ rY x = r x then α rZ * β rY * q (rZ, rY) x else 0)
        (fun rZ _ => Finset.sum_nonneg fun rY _ => ?_) (Finset.mem_univ r)
      split_ifs
      · exact mul_nonneg (mul_nonneg (hα.1 rZ) (hβ.1 rY)) ((hq (rZ, rY)).1 x)
      · exact le_rfl
    simpa only [true_and, ↓reduceIte] using le_trans hsingle hdouble
  have hdiag_zero : ∀ r : Bool → Bool, α r * β r = 0 := by
    intro r
    have hf0 : p (false, r false, r false) = 0 := by
      cases r false <;> [exact h000; exact h011]
    have ht1 : p (true, r true, r true) = 0 := by
      cases r true <;> [exact h100; exact h111]
    have hq0 := hdiag_le r false
    have hq1 := hdiag_le r true
    rw [hf0] at hq0
    rw [ht1] at hq1
    have hqsum : q (r, r) false + q (r, r) true = 1 := by
      have hs := (hq (r, r)).2
      rw [Fintype.sum_bool] at hs
      linarith
    have hle0 : α r * β r ≤ 0 := by
      calc α r * β r = α r * β r * (q (r, r) false + q (r, r) true) := by rw [hqsum, mul_one]
        _ = α r * β r * q (r, r) false + α r * β r * q (r, r) true := by ring
        _ ≤ 0 := by linarith
    exact le_antisymm hle0 (mul_nonneg (hα.1 r) (hβ.1 r))
  let α00 := α (mkRespZ false false)
  let α10 := α (mkRespZ true false)
  let α01 := α (mkRespZ false true)
  let α11 := α (mkRespZ true true)
  let β00 := β (mkRespY false false)
  let β10 := β (mkRespY true false)
  let β01 := β (mkRespY false true)
  let β11 := β (mkRespY true true)
  have hsumα : α00 + α01 + α10 + α11 = 1 := by
    have h := hα.2
    rw [← Equiv.sum_comp respZEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_bool, Fintype.sum_bool] at h
    simp only [respZEquiv, Equiv.coe_fn_symm_mk] at h
    dsimp [α00, α01, α10, α11]
    linarith
  have hsumβ : β00 + β01 + β10 + β11 = 1 := by
    have h := hβ.2
    rw [← Equiv.sum_comp respYEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_bool, Fintype.sum_bool] at h
    simp only [respYEquiv, Equiv.coe_fn_symm_mk] at h
    dsimp [β00, β01, β10, β11]
    linarith
  have hnnα : 0 ≤ α00 ∧ 0 ≤ α10 ∧ 0 ≤ α01 ∧ 0 ≤ α11 :=
    ⟨hα.1 _, hα.1 _, hα.1 _, hα.1 _⟩
  have hnnβ : 0 ≤ β00 ∧ 0 ≤ β10 ∧ 0 ≤ β01 ∧ 0 ≤ β11 :=
    ⟨hβ.1 _, hβ.1 _, hβ.1 _, hβ.1 _⟩
  have hev := antidiag_evans_bounds hα hβ hq hp_eq
  dsimp only at hev
  let a := p (false, true, false)
  let b := p (false, false, true)
  let c := p (true, true, false)
  let d := p (true, false, true)
  have ha : a ≤ (α00 + α01) * (β10 + β11) := by
    have h1 : 1 - (β00 + β01) = β10 + β11 := by linarith
    simpa [a, α00, α01, β00, β01, h1] using hev.1
  have hb : b ≤ (α10 + α11) * (β00 + β01) := by
    have h1 : 1 - (α00 + α01) = α10 + α11 := by linarith
    simpa [b, α00, α01, β00, β01, h1] using hev.2.1
  have hc : c ≤ (α00 + α10) * (β01 + β11) := by
    have h1 : 1 - (β00 + β10) = β01 + β11 := by linarith
    simpa [c, α00, α10, β00, β10, h1] using hev.2.2.1
  have hd : d ≤ (α01 + α11) * (β00 + β10) := by
    have h1 : 1 - (α00 + α10) = α01 + α11 := by linarith
    simpa [d, α00, α10, β00, β10, h1] using hev.2.2.2
  have hsum_abcd : a + b + c + d = 1 := by
    have h := hp.2
    rw [sum_bool_triple] at h
    dsimp [a, b, c, d]
    linarith [h000, h100, h011, h111]
  have h00 : α00 = 0 ∨ β00 = 0 := mul_eq_zero.1 (hdiag_zero (mkRespZ false false))
  have h10 : α10 = 0 ∨ β10 = 0 := mul_eq_zero.1 (hdiag_zero (mkRespZ true false))
  have h01 : α01 = 0 ∨ β01 = 0 := mul_eq_zero.1 (hdiag_zero (mkRespZ false true))
  have h11 : α11 = 0 ∨ β11 = 0 := mul_eq_zero.1 (hdiag_zero (mkRespZ true true))
  change a * b = c * d
  by_cases hα00 : α00 = 0
  · -- Then a > 0 -> α01 > 0 -> β01 = 0, and c > 0 -> α10 > 0 -> β10 = 0,
    -- then c > 0 -> β11 > 0 -> α11 = 0 (Pattern 2).
    have hα01_ne : α01 ≠ 0 := by
      intro h0
      rw [hα00, h0, zero_add, zero_mul] at ha
      linarith [ha_pos]
    have hα10_ne : α10 ≠ 0 := by
      intro h0
      rw [hα00, h0, zero_add, zero_mul] at hc
      linarith [hc_pos]
    have hβ01 : β01 = 0 := Or.resolve_left h01 hα01_ne
    have hβ10 : β10 = 0 := Or.resolve_left h10 hα10_ne
    have hβ11_ne : β11 ≠ 0 := by
      intro h0
      rw [hβ01, h0, zero_add, mul_zero] at hc
      linarith [hc_pos]
    have hα11 : α11 = 0 := Or.resolve_right h11 hβ11_ne
    simp only [hα00, hβ10, hβ01, hα11, zero_add, add_zero] at ha hb hc hd hsumα hsumβ
    have htot : α01 * β11 + α10 * β00 + α10 * β11 + α01 * β00 = 1 := by
      calc α01 * β11 + α10 * β00 + α10 * β11 + α01 * β00
          = (α01 + α10) * (β00 + β11) := by ring
        _ = 1 * 1 := by rw [hsumα, hsumβ]
        _ = 1 := mul_one 1
    have ha_eq : a = α01 * β11 := by linarith
    have hb_eq : b = α10 * β00 := by linarith
    have hc_eq : c = α10 * β11 := by linarith
    have hd_eq : d = α01 * β00 := by linarith
    rw [ha_eq, hb_eq, hc_eq, hd_eq]
    ring
  · -- Since α00 ≠ 0, β00 = 0 -> b > 0 -> β01 > 0 -> α01 = 0, d > 0 -> β10 > 0 -> α10 = 0,
    -- b > 0 -> α11 > 0 -> β11 = 0 (Pattern 1).
    have hβ00 : β00 = 0 := Or.resolve_left h00 hα00
    have hβ01_ne : β01 ≠ 0 := by
      intro h0
      rw [hβ00, h0, zero_add, mul_zero] at hb
      linarith [hb_pos]
    have hβ10_ne : β10 ≠ 0 := by
      intro h0
      rw [hβ00, h0, zero_add, mul_zero] at hd
      linarith [hd_pos]
    have hα01 : α01 = 0 := Or.resolve_right h01 hβ01_ne
    have hα10 : α10 = 0 := Or.resolve_right h10 hβ10_ne
    have hα11_ne : α11 ≠ 0 := by
      intro h0
      rw [hα10, h0, zero_add, zero_mul] at hb
      linarith [hb_pos]
    have hβ11 : β11 = 0 := Or.resolve_left h11 hα11_ne
    simp only [hβ00, hα10, hα01, hβ11, zero_add, add_zero] at ha hb hc hd hsumα hsumβ
    have htot : α00 * β10 + α11 * β01 + α00 * β01 + α11 * β10 = 1 := by
      calc α00 * β10 + α11 * β01 + α00 * β01 + α11 * β10
          = (α00 + α11) * (β01 + β10) := by ring
        _ = 1 * 1 := by rw [hsumα, hsumβ]
        _ = 1 := mul_one 1
    have ha_eq : a = α00 * β10 := by linarith
    have hb_eq : b = α11 * β01 := by linarith
    have hc_eq : c = α00 * β01 := by linarith
    have hd_eq : d = α11 * β10 := by linarith
    rw [ha_eq, hb_eq, hc_eq, hd_eq]
    ring

/-- Explicit counterexample `p4050`: `p(0,1,0) = 2/5, p(0,0,1) = 1/20, p(1,1,0) = 1/20, p(1,0,1) = 1/2`,
zero elsewhere. -/
noncomputable def p4050 : BinCubeDist
  | (false, true, false) => 2 / 5
  | (false, false, true) => 1 / 20
  | (true, true, false) => 1 / 20
  | (true, false, true) => 1 / 2
  | _ => 0

lemma p4050_mem_stdSimplex : p4050 ∈ stdSimplex ℝ (Bool × Bool × Bool) := by
  refine ⟨fun xyz => ?_, ?_⟩
  · rcases xyz with ⟨x, y, z⟩
    cases x <;> cases y <;> cases z <;> norm_num [p4050]
  · rw [sum_bool_triple]
    norm_num [p4050]

lemma p4050_evansTheorem42 : EvansTheorem42 p4050 := by
  rw [evansTheorem42_iff_evansSingleCell p4050_mem_stdSimplex]
  intro ξ
  cases ξ
  · refine ⟨4 / 5, by norm_num, 1 / 2, by norm_num, ?_, ?_, ?_, ?_⟩ <;> norm_num [p4050]
  · refine ⟨1 / 5, by norm_num, 5 / 8, by norm_num, ?_, ?_, ?_, ?_⟩ <;> norm_num [p4050]

lemma p4050_not_inUCModel : ¬ InUCModel p4050 := by
  intro huc
  have hcr := antidiag_face_cross_ratio p4050_mem_stdSimplex
    (by norm_num [p4050]) (by norm_num [p4050]) (by norm_num [p4050]) (by norm_num [p4050])
    (by norm_num [p4050]) (by norm_num [p4050]) (by norm_num [p4050]) (by norm_num [p4050]) huc
  norm_num [p4050] at hcr

/-- **Strict Incompleteness of Evans (2012) Theorem 4.2 for the Binary UC Model**:
there exists a distribution `p ∈ stdSimplex ℝ (Bool × Bool × Bool)` satisfying
`EvansTheorem42 p` that does not belong to `InUCModel p`. -/
theorem evansTheorem42_incomplete_for_UC :
    ∃ p ∈ stdSimplex ℝ (Bool × Bool × Bool), EvansTheorem42 p ∧ ¬ InUCModel p :=
  ⟨p4050, p4050_mem_stdSimplex, p4050_evansTheorem42, p4050_not_inUCModel⟩

/-- Helper: realize a distribution on the anti-diagonal face `a = λ*μ, b = (1-λ)*(1-μ),
c = λ*(1-μ), d = (1-λ)*μ` in `InUCModel`. -/
private lemma antidiag_realizable {lam mu : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1) :
    let p : BinCubeDist := fun xyz => match xyz with
      | (false, true, false) => lam * mu
      | (false, false, true) => (1 - lam) * (1 - mu)
      | (true, true, false) => lam * (1 - mu)
      | (true, false, true) => (1 - lam) * mu
      | _ => 0
    InUCModel p := by
  intro p
  rw [inUCModel_iff_inUCBilinear]
  let α : RespZ Bool Bool → ℝ := fun rZ =>
    if rZ = mkRespZ false false then lam
    else if rZ = mkRespZ true true then 1 - lam else 0
  let β : RespY Bool Bool → ℝ := fun rY =>
    if rY = mkRespY true false then mu
    else if rY = mkRespY false true then 1 - mu else 0
  let q : RespZ Bool Bool × RespY Bool Bool → Bool → ℝ := fun r x =>
    if r.1 = mkRespZ false false ∧ r.2 = mkRespY true false then (if x then 0 else 1)
    else if r.1 = mkRespZ false false ∧ r.2 = mkRespY false true then (if x then 1 else 0)
    else if r.1 = mkRespZ true true ∧ r.2 = mkRespY true false then (if x then 1 else 0)
    else if x then 0 else 1
  have hα_mem : α ∈ stdSimplex ℝ (RespZ Bool Bool) := by
    refine ⟨fun rZ => ?_, ?_⟩
    · dsimp [α]
      split_ifs <;> linarith
    · rw [← Equiv.sum_comp respZEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool,
        Fintype.sum_bool, Fintype.sum_bool]
      have hinj : ∀ z₀ z₁ w₀ w₁ : Bool, mkRespZ z₀ z₁ = mkRespZ w₀ w₁ ↔ z₀ = w₀ ∧ z₁ = w₁ := by
        intro z₀ z₁ w₀ w₁
        constructor
        · intro h
          exact ⟨by simpa using congrFun h false, by simpa using congrFun h true⟩
        · rintro ⟨rfl, rfl⟩; rfl
      simp only [respZEquiv, Equiv.coe_fn_symm_mk, α, hinj]
      norm_num
  have hβ_mem : β ∈ stdSimplex ℝ (RespY Bool Bool) := by
    refine ⟨fun rY => ?_, ?_⟩
    · dsimp [β]
      split_ifs <;> linarith
    · rw [← Equiv.sum_comp respYEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool,
        Fintype.sum_bool, Fintype.sum_bool]
      have hinj : ∀ y₀ y₁ w₀ w₁ : Bool, mkRespY y₀ y₁ = mkRespY w₀ w₁ ↔ y₀ = w₀ ∧ y₁ = w₁ := by
        intro y₀ y₁ w₀ w₁
        constructor
        · intro h
          exact ⟨by simpa using congrFun h false, by simpa using congrFun h true⟩
        · rintro ⟨rfl, rfl⟩; rfl
      simp only [respYEquiv, Equiv.coe_fn_symm_mk, β, hinj]
      norm_num
  have hq_mem : ∀ r, q r ∈ stdSimplex ℝ Bool := by
    intro r
    refine ⟨fun x => ?_, ?_⟩
    · dsimp [q]
      split_ifs <;> norm_num
    · rw [Fintype.sum_bool]
      dsimp [q]
      split_ifs <;> norm_num
  refine ⟨α, hα_mem, β, hβ_mem, q, hq_mem, funext fun ⟨x, y, z⟩ => ?_⟩
  dsimp [ucForward]
  rw [← Equiv.sum_comp respZEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.sum_bool]
  simp_rw [← Equiv.sum_comp respYEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool]
  have hinjZ : ∀ z₀ z₁ w₀ w₁ : Bool, mkRespZ z₀ z₁ = mkRespZ w₀ w₁ ↔ z₀ = w₀ ∧ z₁ = w₁ := by
    intro z₀ z₁ w₀ w₁
    exact ⟨fun h => ⟨by simpa using congrFun h false, by simpa using congrFun h true⟩,
      fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
  have hinjY : ∀ y₀ y₁ w₀ w₁ : Bool, mkRespY y₀ y₁ = mkRespY w₀ w₁ ↔ y₀ = w₀ ∧ y₁ = w₁ := by
    intro y₀ y₁ w₀ w₁
    exact ⟨fun h => ⟨by simpa using congrFun h false, by simpa using congrFun h true⟩,
      fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
  simp only [respZEquiv, respYEquiv, Equiv.coe_fn_symm_mk, α, β, q, hinjZ, hinjY]
  cases x <;> cases y <;> cases z <;>
    simp [p, mkRespZ, mkRespY]

/-- **Non-convexity of the binary UC marginal model**:
there exist two distributions `p₁, p₂ ∈ InUCModel` whose midpoint `(1/2) • p₁ + (1/2) • p₂`
is not in `InUCModel`. -/
theorem ucModel_not_convex :
    ¬ Convex ℝ { p : BinCubeDist | InUCModel p } := by
  intro hconv
  let p₁ : BinCubeDist := fun xyz => match xyz with
    | (false, true, false) => (1 / 2 : ℝ) * (1 / 2)
    | (false, false, true) => (1 - 1 / 2) * (1 - 1 / 2)
    | (true, true, false) => (1 / 2) * (1 - 1 / 2)
    | (true, false, true) => (1 - 1 / 2) * (1 / 2)
    | _ => 0
  let p₂ : BinCubeDist := fun xyz => match xyz with
    | (false, true, false) => (3 / 4 : ℝ) * (3 / 4)
    | (false, false, true) => (1 - 3 / 4) * (1 - 3 / 4)
    | (true, true, false) => (3 / 4) * (1 - 3 / 4)
    | (true, false, true) => (1 - 3 / 4) * (3 / 4)
    | _ => 0
  have hp₁ : InUCModel p₁ := antidiag_realizable (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp₂ : InUCModel p₂ := antidiag_realizable (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmid_uc : InUCModel ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) :=
    hconv hp₁ hp₂ (by norm_num) (by norm_num) (by norm_num)
  have hmid_mem : ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) ∈ stdSimplex ℝ (Bool × Bool × Bool) := by
    refine ⟨fun xyz => ?_, ?_⟩
    · rcases xyz with ⟨x, y, z⟩
      cases x <;> cases y <;> cases z <;> norm_num [p₁, p₂]
    · rw [sum_bool_triple]
      norm_num [p₁, p₂]
  have hcr := antidiag_face_cross_ratio hmid_mem
    (by norm_num [p₁, p₂]) (by norm_num [p₁, p₂]) (by norm_num [p₁, p₂]) (by norm_num [p₁, p₂])
    (by norm_num [p₁, p₂]) (by norm_num [p₁, p₂]) (by norm_num [p₁, p₂]) (by norm_num [p₁, p₂]) hmid_uc
  norm_num [p₁, p₂] at hcr

end BinaryCube

end UCConstraints
