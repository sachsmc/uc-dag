/-
Copyright (c) 2026 Michael C. Sachs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UCConstraints.FiniteProb
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real

/-!
# Exact discretization & bilinear reduction for the UC model

In the unrelated confounding (UC) model (Evans 2012, Figure 3):
  `U₁ → X`, `U₁ → Z`, `U₂ → X`, `U₂ → Y`, `X → Z`, `X → Y`, with `U₁ ⊥⊥ U₂`.

Although `X` has two independent latent parents (`U₁` and `U₂`, giving c-degree 2),
`Z` and `Y` each depend on only a single latent variable. Applying canonical
partitioning to `Z` and `Y` discretises `(U₁, U₂)` to finite response functions
`rZ : ValX → ValZ` and `rY : ValX → ValY` with `R_Z ⊥⊥ R_Y`, while any remaining
latent variation affecting `X` integrates into a conditional distribution
`q (rZ, rY) ∈ stdSimplex ℝ ValX`.

This module proves the **exact equivalence** (`inUCModel_iff_inUCBilinear`):
a distribution `p : ValX × ValY × ValZ → ℝ` arises from *some* measurable UC
structural causal model with arbitrary (possibly continuous/uncountable)
independent latent spaces `(U₁, μ₁)` and `(U₂, μ₂)` if and only if there exist
`α ∈ stdSimplex ℝ (ValX → ValZ)`, `β ∈ stdSimplex ℝ (ValX → ValY)`, and
`q : (ValX → ValZ) × (ValX → ValY) → (ValX → ℝ)` with `∀ r, q r ∈ stdSimplex ℝ ValX`
such that `p = ucForward α β q`.
-/

open MeasureTheory

namespace UCConstraints

section Bilinear

variable {ValX ValY ValZ : Type} [Fintype ValX] [Fintype ValY] [Fintype ValZ]
  [DecidableEq ValX] [DecidableEq ValY] [DecidableEq ValZ]

/-- Response functions for `Z` given `X`. -/
abbrev RespZ (ValX ValZ : Type) := ValX → ValZ

/-- Response functions for `Y` given `X`. -/
abbrev RespY (ValX ValY : Type) := ValX → ValY

/-- The forward map from `(α, β, q)` to the observed marginal distribution `p(x, y, z)`. -/
def ucForward (α : RespZ ValX ValZ → ℝ) (β : RespY ValX ValY → ℝ)
    (q : RespZ ValX ValZ × RespY ValX ValY → ValX → ℝ) :
    ValX × ValY × ValZ → ℝ :=
  fun xyz => ∑ rZ : RespZ ValX ValZ, ∑ rY : RespY ValX ValY,
    if rZ xyz.1 = xyz.2.2 ∧ rY xyz.1 = xyz.2.1
    then α rZ * β rY * q (rZ, rY) xyz.1 else 0

theorem ucForward_nonneg {α : RespZ ValX ValZ → ℝ} {β : RespY ValX ValY → ℝ}
    {q : RespZ ValX ValZ × RespY ValX ValY → ValX → ℝ}
    (hα : ∀ rZ, 0 ≤ α rZ) (hβ : ∀ rY, 0 ≤ β rY) (hq : ∀ r x, 0 ≤ q r x)
    (xyz : ValX × ValY × ValZ) :
    0 ≤ ucForward α β q xyz := by
  refine Finset.sum_nonneg fun rZ _ => Finset.sum_nonneg fun rY _ => ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg (hα rZ) (hβ rY)) (hq (rZ, rY) xyz.1)
  · exact le_rfl

theorem sum_ucForward (α : RespZ ValX ValZ → ℝ) (β : RespY ValX ValY → ℝ)
    (q : RespZ ValX ValZ × RespY ValX ValY → ValX → ℝ)
    (hq_sum : ∀ r, ∑ x : ValX, q r x = 1) :
    ∑ xyz : ValX × ValY × ValZ, ucForward α β q xyz = (∑ rZ, α rZ) * (∑ rY, β rY) := by
  simp only [ucForward]
  rw [Finset.sum_comm]
  have hswap :
      (∑ rZ : RespZ ValX ValZ, ∑ xyz : ValX × ValY × ValZ, ∑ rY : RespY ValX ValY,
        if rZ xyz.1 = xyz.2.2 ∧ rY xyz.1 = xyz.2.1
        then α rZ * β rY * q (rZ, rY) xyz.1 else 0) =
      ∑ rZ : RespZ ValX ValZ, ∑ rY : RespY ValX ValY, ∑ xyz : ValX × ValY × ValZ,
        if rZ xyz.1 = xyz.2.2 ∧ rY xyz.1 = xyz.2.1
        then α rZ * β rY * q (rZ, rY) xyz.1 else 0 :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap]
  have hinner : ∀ (rZ : RespZ ValX ValZ) (rY : RespY ValX ValY),
      (∑ xyz : ValX × ValY × ValZ,
        if rZ xyz.1 = xyz.2.2 ∧ rY xyz.1 = xyz.2.1
        then α rZ * β rY * q (rZ, rY) xyz.1 else 0) = α rZ * β rY := by
    intro rZ rY
    rw [Fintype.sum_prod_type]
    have hx : ∀ x : ValX,
        (∑ yz : ValY × ValZ,
          if rZ x = yz.2 ∧ rY x = yz.1
          then α rZ * β rY * q (rZ, rY) x else 0) = α rZ * β rY * q (rZ, rY) x := by
      intro x
      rw [Fintype.sum_prod_type]
      trans ∑ y : ValY, (if rY x = y then α rZ * β rY * q (rZ, rY) x else 0)
      · refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : rY x = y
        · simp only [hy, and_true, ↓reduceIte]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        · simp only [hy, and_false, ↓reduceIte, Finset.sum_const_zero]
      · simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hsumx : (∑ x : ValX, ∑ yz : ValY × ValZ,
        if rZ x = yz.2 ∧ rY x = yz.1
        then α rZ * β rY * q (rZ, rY) x else 0) = ∑ x : ValX, α rZ * β rY * q (rZ, rY) x :=
      Finset.sum_congr rfl fun x _ => hx x
    rw [hsumx, ← Finset.mul_sum, hq_sum (rZ, rY), mul_one]
  have houter :
      (∑ rZ : RespZ ValX ValZ, ∑ rY : RespY ValX ValY, ∑ xyz : ValX × ValY × ValZ,
        if rZ xyz.1 = xyz.2.2 ∧ rY xyz.1 = xyz.2.1
        then α rZ * β rY * q (rZ, rY) xyz.1 else 0) =
      ∑ rZ : RespZ ValX ValZ, ∑ rY : RespY ValX ValY, α rZ * β rY :=
    Finset.sum_congr rfl fun rZ _ => Finset.sum_congr rfl fun rY _ => hinner rZ rY
  rw [houter]
  exact (Finset.sum_mul_sum _ _ _ _).symm

theorem ucForward_mem_stdSimplex {α : RespZ ValX ValZ → ℝ} {β : RespY ValX ValY → ℝ}
    {q : RespZ ValX ValZ × RespY ValX ValY → ValX → ℝ}
    (hα : α ∈ stdSimplex ℝ (RespZ ValX ValZ))
    (hβ : β ∈ stdSimplex ℝ (RespY ValX ValY))
    (hq : ∀ r, q r ∈ stdSimplex ℝ ValX) :
    ucForward α β q ∈ stdSimplex ℝ (ValX × ValY × ValZ) :=
  ⟨ucForward_nonneg hα.1 hβ.1 (fun r x => (hq r).1 x),
    by rw [sum_ucForward α β q (fun r => (hq r).2), hα.2, hβ.2, one_mul]⟩

/-- Finite bilinear parameterization of the UC marginal model. -/
def InUCBilinear (p : ValX × ValY × ValZ → ℝ) : Prop :=
  ∃ α ∈ stdSimplex ℝ (RespZ ValX ValZ),
  ∃ β ∈ stdSimplex ℝ (RespY ValX ValY),
  ∃ q : RespZ ValX ValZ × RespY ValX ValY → ValX → ℝ,
    (∀ r, q r ∈ stdSimplex ℝ ValX) ∧ p = ucForward α β q

end Bilinear

section MeasurableSCM

/-- A measurable UC structural causal model over arbitrary (possibly uncountable)
independent latent spaces `(U₁, μ₁)` and `(U₂, μ₂)`. Discrete measurable spaces (`⊤`)
are used on the finite observed types `ValX, ValY, ValZ`. -/
structure MeasurableUCSCM (ValX ValY ValZ : Type) where
  U₁ : Type
  U₂ : Type
  [instM₁ : MeasurableSpace U₁]
  [instM₂ : MeasurableSpace U₂]
  μ₁ : Measure U₁
  μ₂ : Measure U₂
  [instP₁ : IsProbabilityMeasure μ₁]
  [instP₂ : IsProbabilityMeasure μ₂]
  fX : U₁ × U₂ → ValX
  fZ : ValX → U₁ → ValZ
  fY : ValX → U₂ → ValY
  measurable_fX : @Measurable (U₁ × U₂) ValX _ ⊤ fX
  measurable_fZ : ∀ x, @Measurable U₁ ValZ _ ⊤ (fZ x)
  measurable_fY : ∀ x, @Measurable U₂ ValY _ ⊤ (fY x)

attribute [instance] MeasurableUCSCM.instM₁ MeasurableUCSCM.instM₂
  MeasurableUCSCM.instP₁ MeasurableUCSCM.instP₂

namespace MeasurableUCSCM

variable {ValX ValY ValZ : Type} (M : MeasurableUCSCM ValX ValY ValZ)

/-- The observed joint marginal distribution induced by `M` on `ValX × ValY × ValZ`. -/
noncomputable def obsDist : ValX × ValY × ValZ → ℝ :=
  fun xyz => (M.μ₁.prod M.μ₂).real
    { u : M.U₁ × M.U₂ | M.fX u = xyz.1 ∧ M.fZ xyz.1 u.1 = xyz.2.2 ∧ M.fY xyz.1 u.2 = xyz.2.1 }

/-- Response function induced by `u₁ : M.U₁` on `Z`. -/
def phiZ (u₁ : M.U₁) : RespZ ValX ValZ := fun x => M.fZ x u₁

/-- Response function induced by `u₂ : M.U₂` on `Y`. -/
def phiY (u₂ : M.U₂) : RespY ValX ValY := fun x => M.fY x u₂

lemma measurableSet_phiZ_preimage [Fintype ValX] (rZ : RespZ ValX ValZ) :
    MeasurableSet (M.phiZ ⁻¹' {rZ}) := by
  have heq : M.phiZ ⁻¹' {rZ} = ⋂ x : ValX, (M.fZ x) ⁻¹' {rZ x} := by
    ext u₁
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, funext_iff]
    rfl
  rw [heq]
  refine MeasurableSet.iInter fun x => ?_
  exact M.measurable_fZ x (by trivial)

lemma measurableSet_phiY_preimage [Fintype ValX] (rY : RespY ValX ValY) :
    MeasurableSet (M.phiY ⁻¹' {rY}) := by
  have heq : M.phiY ⁻¹' {rY} = ⋂ x : ValX, (M.fY x) ⁻¹' {rY x} := by
    ext u₂
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, funext_iff]
    rfl
  rw [heq]
  refine MeasurableSet.iInter fun x => ?_
  exact M.measurable_fY x (by trivial)

lemma measurableSet_fX_preimage (x : ValX) :
    MeasurableSet (M.fX ⁻¹' {x}) :=
  M.measurable_fX (by trivial)

end MeasurableUCSCM

/-- Membership in the UC marginal model with arbitrary measurable independent latents. -/
def InUCModel {ValX ValY ValZ : Type} (p : ValX × ValY × ValZ → ℝ) : Prop :=
  ∃ M : MeasurableUCSCM ValX ValY ValZ, p = M.obsDist

section Discretization

variable {ValX ValY ValZ : Type} [Fintype ValX] [Fintype ValY] [Fintype ValZ]
  [DecidableEq ValX] [DecidableEq ValY] [DecidableEq ValZ] [Nonempty ValX]

/-- Helper: finite disjoint union sum for `Measure.real` over a `Fintype`. -/
private lemma measureReal_iUnion_fintype {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (S : ι → Set Ω)
    (hS : ∀ i, MeasurableSet (S i)) (hdisj : Pairwise fun i j => Disjoint (S i) (S j)) :
    μ.real (⋃ i, S i) = ∑ i, μ.real (S i) := by
  rw [measureReal_def, measure_iUnion hdisj hS, ENNReal.tsum_toReal_eq]
  · simp only [measureReal_def]
    exact tsum_fintype _
  · intro i
    exact measure_ne_top μ (S i)

/-- **Soundness (Arbitrary measurable UC-SCM → finite bilinear model)**:
Every observed distribution of an arbitrary measurable UC-SCM admits a
finite bilinear representation `(α, β, q)`. -/
theorem inUCModel_to_inUCBilinear {p : ValX × ValY × ValZ → ℝ}
    (hp : InUCModel p) : InUCBilinear p := by
  rcases hp with ⟨M, rfl⟩
  let α : RespZ ValX ValZ → ℝ := fun rZ => M.μ₁.real (M.phiZ ⁻¹' {rZ})
  let β : RespY ValX ValY → ℝ := fun rY => M.μ₂.real (M.phiY ⁻¹' {rY})
  let q : RespZ ValX ValZ × RespY ValX ValY → ValX → ℝ := fun r x =>
    if α r.1 * β r.2 = 0 then uniformDist ValX x
    else (M.μ₁.prod M.μ₂).real
      (M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {r.1}) ×ˢ (M.phiY ⁻¹' {r.2}))) / (α r.1 * β r.2)
  have hα_mem : α ∈ stdSimplex ℝ (RespZ ValX ValZ) := by
    refine ⟨fun _ => measureReal_nonneg, ?_⟩
    have huniv : (⋃ rZ : RespZ ValX ValZ, M.phiZ ⁻¹' {rZ}) = Set.univ := by
      ext u₁; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ,
        iff_true]
      exact ⟨M.phiZ u₁, rfl⟩
    have hdisj : Pairwise fun a b : RespZ ValX ValZ =>
        Disjoint (M.phiZ ⁻¹' {a}) (M.phiZ ⁻¹' {b}) := by
      intro a b hab
      rw [Set.disjoint_left]
      intro u₁ ha hb
      exact hab (ha.symm.trans hb)
    have hsum := measureReal_iUnion_fintype M.μ₁ (fun rZ => M.phiZ ⁻¹' {rZ})
      M.measurableSet_phiZ_preimage hdisj
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one] at hsum
    exact hsum.symm
  have hβ_mem : β ∈ stdSimplex ℝ (RespY ValX ValY) := by
    refine ⟨fun _ => measureReal_nonneg, ?_⟩
    have huniv : (⋃ rY : RespY ValX ValY, M.phiY ⁻¹' {rY}) = Set.univ := by
      ext u₂; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ,
        iff_true]
      exact ⟨M.phiY u₂, rfl⟩
    have hdisj : Pairwise fun a b : RespY ValX ValY =>
        Disjoint (M.phiY ⁻¹' {a}) (M.phiY ⁻¹' {b}) := by
      intro a b hab
      rw [Set.disjoint_left]
      intro u₂ ha hb
      exact hab (ha.symm.trans hb)
    have hsum := measureReal_iUnion_fintype M.μ₂ (fun rY => M.phiY ⁻¹' {rY})
      M.measurableSet_phiY_preimage hdisj
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one] at hsum
    exact hsum.symm
  have hq_mem : ∀ r, q r ∈ stdSimplex ℝ ValX := by
    rintro ⟨rZ, rY⟩
    by_cases h0 : α rZ * β rY = 0
    · simp only [q, h0, ↓reduceIte]
      exact uniformDist_mem_stdSimplex ValX
    · have hpos : 0 < α rZ * β rY :=
        lt_of_le_of_ne (mul_nonneg (hα_mem.1 rZ) (hβ_mem.1 rY)) (Ne.symm h0)
      refine ⟨fun x => ?_, ?_⟩
      · simp only [q, h0, ↓reduceIte]
        exact div_nonneg measureReal_nonneg hpos.le
      · simp only [q, h0, ↓reduceIte]
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        have hunion :
            (⋃ x : ValX, M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY}))) =
              ((M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY})) := by
          ext u
          simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
          constructor
          · rintro ⟨_, _, h⟩; exact h
          · intro h; exact ⟨M.fX u, rfl, h⟩
        have hdisj : Pairwise fun a b : ValX => Disjoint
            (M.fX ⁻¹' {a} ∩ ((M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY})))
            (M.fX ⁻¹' {b} ∩ ((M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY}))) := by
          intro a b hab
          rw [Set.disjoint_left]
          rintro u ⟨ha, _⟩ ⟨hb, _⟩
          exact hab (ha.symm.trans hb)
        have hmeas : ∀ x : ValX,
            MeasurableSet (M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY}))) := fun x =>
          (M.measurableSet_fX_preimage x).inter
            ((M.measurableSet_phiZ_preimage rZ).prod (M.measurableSet_phiY_preimage rY))
        have hsum := measureReal_iUnion_fintype (M.μ₁.prod M.μ₂) _ hmeas hdisj
        rw [hunion, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul] at hsum
        rw [← hsum]
        exact mul_inv_cancel₀ h0
  refine ⟨α, hα_mem, β, hβ_mem, q, hq_mem, funext fun ⟨x, y, z⟩ => ?_⟩
  have hset :
      { u : M.U₁ × M.U₂ | M.fX u = x ∧ M.fZ x u.1 = z ∧ M.fY x u.2 = y } =
        ⋃ r : RespZ ValX ValZ × RespY ValX ValY,
          if r.1 x = z ∧ r.2 x = y
          then M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {r.1}) ×ˢ (M.phiY ⁻¹' {r.2})) else ∅ := by
    ext ⟨u₁, u₂⟩
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hx, hz, hy⟩
      refine ⟨(M.phiZ u₁, M.phiY u₂), ?_⟩
      have hcond : M.phiZ u₁ x = z ∧ M.phiY u₂ x = y := ⟨hz, hy⟩
      rw [if_pos hcond]
      exact ⟨hx, rfl, rfl⟩
    · rintro ⟨⟨rZ, rY⟩, hu⟩
      split_ifs at hu with hcond
      · rcases hu with ⟨hx, hz, hy⟩
        have hz' : M.phiZ u₁ = rZ := hz
        have hy' : M.phiY u₂ = rY := hy
        rw [← hz', ← hy'] at hcond
        exact ⟨hx, hcond.1, hcond.2⟩
      · exact False.elim hu
  have hdisj : Pairwise fun a b : RespZ ValX ValZ × RespY ValX ValY => Disjoint
      (if a.1 x = z ∧ a.2 x = y
       then M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {a.1}) ×ˢ (M.phiY ⁻¹' {a.2})) else ∅)
      (if b.1 x = z ∧ b.2 x = y
       then M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {b.1}) ×ˢ (M.phiY ⁻¹' {b.2})) else ∅) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro ⟨u₁, u₂⟩ ha hb
    split_ifs at ha
    · split_ifs at hb
      · exact hab (Prod.ext (ha.2.1.symm.trans hb.2.1) (ha.2.2.symm.trans hb.2.2))
      · exact False.elim hb
    · exact False.elim ha
  have hmeas : ∀ r : RespZ ValX ValZ × RespY ValX ValY, MeasurableSet
      (if r.1 x = z ∧ r.2 x = y
       then M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {r.1}) ×ˢ (M.phiY ⁻¹' {r.2})) else ∅) := by
    intro ⟨rZ, rY⟩
    split_ifs
    · exact (M.measurableSet_fX_preimage x).inter
        ((M.measurableSet_phiZ_preimage rZ).prod (M.measurableSet_phiY_preimage rY))
    · exact MeasurableSet.empty
  rw [MeasurableUCSCM.obsDist, hset, measureReal_iUnion_fintype (M.μ₁.prod M.μ₂) _ hmeas hdisj,
    Fintype.sum_prod_type]
  simp only [ucForward]
  refine Finset.sum_congr rfl fun rZ _ => Finset.sum_congr rfl fun rY _ => ?_
  by_cases hcond : rZ x = z ∧ rY x = y
  · simp only [hcond, and_self, ↓reduceIte]
    by_cases h0 : α rZ * β rY = 0
    · have hle : (M.μ₁.prod M.μ₂).real
          (M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY}))) ≤ α rZ * β rY := by
        have hsub : (M.μ₁.prod M.μ₂)
            (M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY}))) ≤
            (M.μ₁.prod M.μ₂) ((M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY})) :=
          measure_mono Set.inter_subset_right
        have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hsub
        rw [Measure.prod_prod, ENNReal.toReal_mul] at hreal
        exact hreal
      have hzero : (M.μ₁.prod M.μ₂).real
          (M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY}))) = 0 :=
        le_antisymm (hle.trans h0.le) measureReal_nonneg
      rw [hzero, h0, zero_mul]
    · simp only [q, h0, ↓reduceIte]
      rw [mul_div_cancel₀ _ h0]
  · simp only [hcond, ↓reduceIte, measureReal_empty]

/-- Finite discrete probability measure induced by `w ∈ stdSimplex ℝ Ω` on `[Fintype Ω]`
with the discrete measurable space `⊤`. -/
noncomputable def simplexMeasure {Ω : Type} [Fintype Ω] (w : Ω → ℝ) :
    @Measure Ω ⊤ :=
  letI : MeasurableSpace Ω := ⊤
  ∑ a : Ω, ENNReal.ofReal (w a) • Measure.dirac a

lemma simplexMeasure_isProbability {Ω : Type} [Fintype Ω] {w : Ω → ℝ}
    (hw : w ∈ stdSimplex ℝ Ω) :
    @IsProbabilityMeasure Ω ⊤ (simplexMeasure w) := by
  letI : MeasurableSpace Ω := ⊤
  refine ⟨?_⟩
  simp only [simplexMeasure, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.smul_apply, smul_eq_mul]
  have h1 : ∀ x : Ω, (Measure.dirac x) Set.univ = 1 :=
    fun x => Measure.dirac_apply_of_mem (Set.mem_univ x)
  simp_rw [h1, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hw.1 a), hw.2, ENNReal.ofReal_one]

lemma lintegral_simplexMeasure {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ENNReal) :
    @lintegral Ω ⊤ (simplexMeasure w) f = ∑ a : Ω, ENNReal.ofReal (w a) * f a := by
  letI : MeasurableSpace Ω := ⊤
  haveI : DiscreteMeasurableSpace Ω := ⟨fun _ => trivial⟩
  simp only [simplexMeasure, lintegral_finsetSum_measure, lintegral_smul_measure,
    smul_eq_mul, lintegral_dirac' _ Measurable.of_discrete]

omit [Nonempty ValX] in
/-- **Completeness (finite bilinear model → finite deterministic measurable UC-SCM)**:
Every `(α, β, q)` in `InUCBilinear` is realized by an explicit finite deterministic
measurable UC-SCM with `U₁ = RespZ × ((RespZ × RespY) → ValX)` and `U₂ = RespY`. -/
theorem inUCBilinear_to_inUCModel {p : ValX × ValY × ValZ → ℝ}
    (hp : InUCBilinear p) : InUCModel p := by
  rcases hp with ⟨α, hα, β, hβ, q, hq, rfl⟩
  let U₁ := RespZ ValX ValZ × (RespZ ValX ValZ × RespY ValX ValY → ValX)
  let U₂ := RespY ValX ValY
  letI : MeasurableSpace U₁ := ⊤
  letI : MeasurableSpace U₂ := ⊤
  haveI : DiscreteMeasurableSpace U₁ := ⟨fun _ => trivial⟩
  haveI : DiscreteMeasurableSpace U₂ := ⟨fun _ => trivial⟩
  let w₁ : U₁ → ℝ := condProdDist α (fun _ => piProdDist q)
  have hw₁ : w₁ ∈ stdSimplex ℝ U₁ :=
    condProdDist_mem_stdSimplex α (fun _ => piProdDist q) hα
      (fun _ => piProdDist_mem_stdSimplex q hq)
  letI : IsProbabilityMeasure (simplexMeasure w₁) := simplexMeasure_isProbability hw₁
  letI : IsProbabilityMeasure (simplexMeasure β) := simplexMeasure_isProbability hβ
  let M : MeasurableUCSCM ValX ValY ValZ := {
    U₁ := U₁
    U₂ := U₂
    instM₁ := ⊤
    instM₂ := ⊤
    μ₁ := simplexMeasure w₁
    μ₂ := simplexMeasure β
    instP₁ := simplexMeasure_isProbability hw₁
    instP₂ := simplexMeasure_isProbability hβ
    fX := fun ⟨⟨rZ, g⟩, rY⟩ => g (rZ, rY)
    fZ := fun x ⟨rZ, _⟩ => rZ x
    fY := fun x rY => rY x
    measurable_fX := by
      letI : MeasurableSpace ValX := ⊤
      exact Measurable.of_discrete
    measurable_fZ := by
      intro x
      letI : MeasurableSpace ValZ := ⊤
      exact Measurable.of_discrete
    measurable_fY := by
      intro x
      letI : MeasurableSpace ValY := ⊤
      exact Measurable.of_discrete
  }
  refine ⟨M, funext fun ⟨x, y, z⟩ => ?_⟩
  have hprod_sum : ∀ (S : Set (U₁ × U₂)) [DecidablePred (· ∈ S)],
      (M.μ₁.prod M.μ₂).real S =
        ∑ u₁ : U₁, ∑ u₂ : U₂, if (u₁, u₂) ∈ S then w₁ u₁ * β u₂ else 0 := by
    intro S _
    have hS : MeasurableSet S := Set.toFinite S |>.measurableSet
    rw [measureReal_def, Measure.prod_apply hS]
    change (∫⁻ u₁ : U₁, (simplexMeasure β) (Prod.mk u₁ ⁻¹' S) ∂(simplexMeasure w₁)).toReal = _
    rw [lintegral_simplexMeasure]
    have hinner : ∀ u₁ : U₁,
        (simplexMeasure β) (Prod.mk u₁ ⁻¹' S) =
          ∑ u₂ : U₂, if (u₁, u₂) ∈ S then ENNReal.ofReal (β u₂) else 0 := by
      intro u₁
      simp only [simplexMeasure, Measure.coe_finsetSum, Finset.sum_apply,
        Measure.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun u₂ _ => ?_
      rw [Measure.dirac_apply' u₂ (Set.toFinite _).measurableSet]
      by_cases hmem : (u₁, u₂) ∈ S
      · rw [if_pos hmem, Set.indicator_of_mem (by exact hmem), Pi.one_apply, mul_one]
      · rw [if_neg hmem, Set.indicator_of_notMem (by exact hmem), mul_zero]
    simp_rw [hinner, Finset.mul_sum]
    rw [ENNReal.toReal_sum (fun u₁ _ => ENNReal.sum_ne_top.2 fun u₂ _ => by
      split_ifs <;> simp [ENNReal.mul_ne_top])]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    rw [ENNReal.toReal_sum (fun u₂ _ => by split_ifs <;> simp [ENNReal.mul_ne_top])]
    refine Finset.sum_congr rfl fun u₂ _ => ?_
    by_cases hmem : (u₁, u₂) ∈ S
    · simp only [hmem, ↓reduceIte, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (hw₁.1 u₁), ENNReal.toReal_ofReal (hβ.1 u₂)]
    · simp only [hmem, ↓reduceIte, mul_zero, ENNReal.toReal_zero]
  rw [MeasurableUCSCM.obsDist, hprod_sum]
  simp only [Set.mem_setOf_eq, M]
  rw [Fintype.sum_prod_type]
  have hswap :
      (∑ rZ : RespZ ValX ValZ, ∑ g : (RespZ ValX ValZ × RespY ValX ValY → ValX), ∑ rY : RespY ValX ValY,
        if g (rZ, rY) = x ∧ rZ x = z ∧ rY x = y then w₁ (rZ, g) * β rY else 0) =
      ∑ rZ : RespZ ValX ValZ, ∑ rY : RespY ValX ValY, ∑ g : (RespZ ValX ValZ × RespY ValX ValY → ValX),
        if g (rZ, rY) = x ∧ rZ x = z ∧ rY x = y then w₁ (rZ, g) * β rY else 0 :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap]
  simp only [ucForward]
  refine Finset.sum_congr rfl fun rZ _ => Finset.sum_congr rfl fun rY _ => ?_
  by_cases hcond : rZ x = z ∧ rY x = y
  · simp only [hcond, and_true, ↓reduceIte, w₁, condProdDist_apply]
    have hpull :
        (∑ g : (RespZ ValX ValZ × RespY ValX ValY → ValX),
          if g (rZ, rY) = x then α rZ * piProdDist q g * β rY else 0) =
        α rZ * β rY * ∑ g ∈ Finset.univ.filter (fun g => g (rZ, rY) = x), piProdDist q g := by
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      split_ifs <;> ring
    rw [hpull, sum_piProdDist_eval_eq q (fun r => (hq r).2) (rZ, rY) x]
  · simp only [hcond, ↓reduceIte, and_false, Finset.sum_const_zero]

/-- **Main Discretization Theorem**:
The arbitrary measurable UC-SCM model and the finite bilinear model coincide. -/
theorem inUCModel_iff_inUCBilinear {p : ValX × ValY × ValZ → ℝ} :
    InUCModel p ↔ InUCBilinear p :=
  ⟨inUCModel_to_inUCBilinear, inUCBilinear_to_inUCModel⟩

end Discretization

end MeasurableSCM

end UCConstraints
