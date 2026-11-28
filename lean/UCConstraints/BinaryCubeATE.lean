/-
Copyright (c) 2026 Michael C. Sachs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UCConstraints.BinaryCubeElimination

/-!
# The average treatment effect

The average treatment effect of `X` on `Y` is

`ATE = P(Y(1) = 1) - P(Y(0) = 1)`,

the difference between the proportion with `Y = 1` if everyone were treated and if no one
were. It depends only on the `Y`-response types: in the coordinates of chapter 5,
`ATE = (1 - b₁) - (1 - b₀) = b₀ - b₁` (`ateOf_betaOf`). The data do not determine it. The
question is which values `δ` are compatible with an observed `p`: the *identified set*
`{δ | InUCModelATE p δ}`.

The chapter repeats the reductions of the earlier chapters with the effect carried along.

1. `inUCModelATE_iff_inUCBilinearATE`: `δ` is the effect of some UC structural model with
   observed distribution `p` exactly when it is the effect `ateOf β` of some response-type
   description `(α, β, q)` of `p`.
2. `inUCModelATE_iff_4d_t_eliminated`: setting `b₁ = b₀ - δ` and eliminating `t` as in
   chapter 6 leaves an exact characterization in the four unknowns `(a₀, a₁, b₀, s)`.
3. `inUCModelATE_implies_evans`: every compatible `δ` satisfies Evans's single-cell bounds
   with `b₁ = b₀ - δ`. These bounds treat the two arms separately, so they give an
   interval of effects.
4. `p4545_ate_iff`: for the UC distribution `p4545`, the identified set is the two points
   `{-4/5, 0}`, and `uc_ate_strictly_tighter_than_evans`: Evans's bounds allow `δ = -2/5`,
   which UC excludes.

## Why two points

`p4545` lies on the anti-diagonal face, so, as in chapter 4, no pile may have `rY = rZ`:
`Y` and `Z` never respond to `X` in the same way. Combined with the single-cell bounds, the
case analysis in the proof finds two kinds of explanation for `p4545`.

* `Z` ignores `X` (always `0` or always `1`, each with probability `1/2`), and `Y` responds
  strongly to `X`: `Y = 1 - X` with probability `9/10` and `Y = X` with probability `1/10`.
  The effect is `1/10 - 9/10 = -4/5`.
* `Y` ignores `X` (always `0` or always `1`, each with probability `1/2`), and `Z` carries the
  dependence on `X` instead: `Z = X` with probability `9/10` and `Z = 1 - X` with probability
  `1/10`. The effect is `0`.

The data cannot tell which outcome carries the dependence on the treatment, and no UC model
with an effect in between reproduces `p4545`. So the identified set is not an interval. Bounds that treat
the arms separately, such as Evans's, cannot see this; R computes that they allow every
`δ` in `[-4/5, 0]`.

In the R package's cell order, `p4545` is the vector `(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)`.
-/

open MeasureTheory

namespace UCConstraints

section BinaryCubeATE

/-- The average treatment effect `P(Y(1) = 1) - P(Y(0) = 1)` of a distribution `β` of
`Y`-response types. -/
def ateOf (β : RespY Bool Bool → ℝ) : ℝ :=
  (∑ rY : RespY Bool Bool, if rY true = true then β rY else 0) -
  (∑ rY : RespY Bool Bool, if rY false = true then β rY else 0)

/-- In interventional coordinates the effect is `b₀ - b₁`. -/
@[simp] lemma ateOf_betaOf (b₀ b₁ t : ℝ) :
    ateOf (betaOf b₀ b₁ t) = b₀ - b₁ := by
  dsimp [ateOf]
  simp_rw [← Equiv.sum_comp respYEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [respYEquiv, Equiv.coe_fn_symm_mk, mkRespY_false, mkRespY_true, betaOf_mk]
  norm_num
  ring

/-- The average treatment effect of a UC structural model: the probability under `μ₂` that
`Y` would be `1` under treatment `1`, minus the same under treatment `0`. -/
noncomputable def MeasurableUCSCM.ate (M : MeasurableUCSCM Bool Bool Bool) : ℝ :=
  M.μ₂.real { u₂ : M.U₂ | M.fY true u₂ = true } -
  M.μ₂.real { u₂ : M.U₂ | M.fY false u₂ = true }

/-- `δ` is compatible with `p`: some UC structural model has observed distribution `p` and
average treatment effect `δ`. -/
def InUCModelATE (p : BinCubeDist) (δ : ℝ) : Prop :=
  ∃ M : MeasurableUCSCM Bool Bool Bool, p = M.obsDist ∧ M.ate = δ

/-- `δ` is compatible with `p` in the response-type description: some `(α, β, q)` with
`p = ucForward α β q` has `ateOf β = δ`. -/
def InUCBilinearATE (p : BinCubeDist) (δ : ℝ) : Prop :=
  ∃ α ∈ stdSimplex ℝ (RespZ Bool Bool),
  ∃ β ∈ stdSimplex ℝ (RespY Bool Bool),
  ∃ q : RespZ Bool Bool × RespY Bool Bool → Bool → ℝ,
    (∀ r, q r ∈ stdSimplex ℝ Bool) ∧ p = ucForward α β q ∧ ateOf β = δ

private lemma measureReal_iUnion_fintype' {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (S : ι → Set Ω)
    (hS : ∀ i, MeasurableSet (S i)) (hdisj : Pairwise fun i j => Disjoint (S i) (S j)) :
    μ.real (⋃ i, S i) = ∑ i, μ.real (S i) := by
  rw [measureReal_def, measure_iUnion hdisj hS, ENNReal.tsum_toReal_eq]
  · simp [measureReal_def]
  · intro i; exact measure_ne_top μ (S i)

/-- **The effect in the response-type description.** A value `δ` is the effect of some UC
structural model with observed distribution `p` if and only if it is the effect of some
response-type description of `p`. -/
theorem inUCModelATE_iff_inUCBilinearATE (p : BinCubeDist) (δ : ℝ) :
    InUCModelATE p δ ↔ InUCBilinearATE p δ := by
  constructor
  · rintro ⟨M, hp, hate⟩
    let α : RespZ Bool Bool → ℝ := fun rZ => M.μ₁.real (M.phiZ ⁻¹' {rZ})
    let β : RespY Bool Bool → ℝ := fun rY => M.μ₂.real (M.phiY ⁻¹' {rY})
    have hα_mem : α ∈ stdSimplex ℝ (RespZ Bool Bool) := by
      refine ⟨fun rZ => measureReal_nonneg, ?_⟩
      have hunion : (⋃ rZ : RespZ Bool Bool, M.phiZ ⁻¹' {rZ}) = Set.univ := by
        ext u₁; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
        exact ⟨M.phiZ u₁, rfl⟩
      have hdisj : Pairwise fun a b : RespZ Bool Bool => Disjoint (M.phiZ ⁻¹' {a}) (M.phiZ ⁻¹' {b}) := by
        intro a b hab; rw [Set.disjoint_left]; intro u₁ ha hb; exact hab (ha.symm.trans hb)
      have hsum := measureReal_iUnion_fintype' M.μ₁ (fun rZ => M.phiZ ⁻¹' {rZ})
        M.measurableSet_phiZ_preimage hdisj
      rw [hunion, probReal_univ] at hsum
      exact hsum.symm
    have hβ_mem : β ∈ stdSimplex ℝ (RespY Bool Bool) := by
      refine ⟨fun rY => measureReal_nonneg, ?_⟩
      have hunion : (⋃ rY : RespY Bool Bool, M.phiY ⁻¹' {rY}) = Set.univ := by
        ext u₂; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
        exact ⟨M.phiY u₂, rfl⟩
      have hdisj : Pairwise fun a b : RespY Bool Bool => Disjoint (M.phiY ⁻¹' {a}) (M.phiY ⁻¹' {b}) := by
        intro a b hab; rw [Set.disjoint_left]; intro u₂ ha hb; exact hab (ha.symm.trans hb)
      have hsum := measureReal_iUnion_fintype' M.μ₂ (fun rY => M.phiY ⁻¹' {rY})
        M.measurableSet_phiY_preimage hdisj
      rw [hunion, probReal_univ] at hsum
      exact hsum.symm
    let q : RespZ Bool Bool × RespY Bool Bool → Bool → ℝ := fun ⟨rZ, rY⟩ x =>
      if α rZ * β rY = 0 then (if x = false then 1 else 0)
      else (M.μ₁.prod M.μ₂).real (M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY}))) / (α rZ * β rY)
    have hq_mem : ∀ r, q r ∈ stdSimplex ℝ Bool := by
      rintro ⟨rZ, rY⟩
      refine ⟨fun x => ?_, ?_⟩
      · dsimp [q]; split_ifs
        · exact zero_le_one
        · exact le_rfl
        · exact div_nonneg measureReal_nonneg (mul_nonneg (hα_mem.1 rZ) (hβ_mem.1 rY))
      · dsimp [q]; by_cases h0 : α rZ * β rY = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte, div_eq_mul_inv, ← Finset.sum_mul]
          have hunion : (⋃ x : Bool, M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY}))) =
              (M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY}) := by
            ext ⟨u₁, u₂⟩; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
            constructor
            · rintro ⟨_, _, h2⟩; exact h2
            · intro h2; exact ⟨M.fX (u₁, u₂), rfl, h2⟩
          have hdisj : Pairwise fun a b : Bool =>
              Disjoint (M.fX ⁻¹' {a} ∩ ((M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY})))
                       (M.fX ⁻¹' {b} ∩ ((M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY}))) := by
            intro a b hab; rw [Set.disjoint_left]; rintro u ⟨ha, _⟩ ⟨hb, _⟩; exact hab (ha.symm.trans hb)
          have hmeas : ∀ x : Bool, MeasurableSet (M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY}))) :=
            fun x => (M.measurableSet_fX_preimage x).inter
              ((M.measurableSet_phiZ_preimage rZ).prod (M.measurableSet_phiY_preimage rY))
          have hsum := measureReal_iUnion_fintype' (M.μ₁.prod M.μ₂) _ hmeas hdisj
          rw [hunion, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul] at hsum
          change (∑ x : Bool, (M.μ₁.prod M.μ₂).real
            (M.fX ⁻¹' {x} ∩ (M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY}))) * (α rZ * β rY)⁻¹ = 1
          rw [← hsum]
          exact mul_inv_cancel₀ h0
    have hp_eq : p = ucForward α β q := by
      rw [hp]; funext ⟨x, y, z⟩
      have hset :
          { u : M.U₁ × M.U₂ | M.fX u = x ∧ M.fZ x u.1 = z ∧ M.fY x u.2 = y } =
            ⋃ r : RespZ Bool Bool × RespY Bool Bool,
              if r.1 x = z ∧ r.2 x = y
              then M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {r.1}) ×ˢ (M.phiY ⁻¹' {r.2})) else ∅ := by
        ext ⟨u₁, u₂⟩; simp only [Set.mem_setOf_eq, Set.mem_iUnion]
        constructor
        · rintro ⟨hx, hz, hy⟩
          refine ⟨(M.phiZ u₁, M.phiY u₂), ?_⟩
          have hc : M.phiZ u₁ x = z ∧ M.phiY u₂ x = y := ⟨hz, hy⟩
          rw [if_pos hc]; exact ⟨hx, rfl, rfl⟩
        · rintro ⟨⟨rZ, rY⟩, hu⟩
          split_ifs at hu with hc
          · rcases hu with ⟨hx, hz, hy⟩
            have hz' : M.phiZ u₁ = rZ := hz
            have hy' : M.phiY u₂ = rY := hy
            rw [← hz', ← hy'] at hc
            exact ⟨hx, hc.1, hc.2⟩
          · exact False.elim hu
      have hdisj : Pairwise fun a b : RespZ Bool Bool × RespY Bool Bool => Disjoint
          (if a.1 x = z ∧ a.2 x = y
           then M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {a.1}) ×ˢ (M.phiY ⁻¹' {a.2})) else ∅)
          (if b.1 x = z ∧ b.2 x = y
           then M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {b.1}) ×ˢ (M.phiY ⁻¹' {b.2})) else ∅) := by
        intro a b hab; rw [Set.disjoint_left]; intro ⟨u₁, u₂⟩ ha hb
        split_ifs at ha
        · split_ifs at hb
          · exact hab (Prod.ext (ha.2.1.symm.trans hb.2.1) (ha.2.2.symm.trans hb.2.2))
          · exact False.elim hb
        · exact False.elim ha
      have hmeas : ∀ r : RespZ Bool Bool × RespY Bool Bool, MeasurableSet
          (if r.1 x = z ∧ r.2 x = y
           then M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {r.1}) ×ˢ (M.phiY ⁻¹' {r.2})) else ∅) := by
        intro ⟨rZ, rY⟩; split_ifs
        · exact (M.measurableSet_fX_preimage x).inter
            ((M.measurableSet_phiZ_preimage rZ).prod (M.measurableSet_phiY_preimage rY))
        · exact MeasurableSet.empty
      rw [MeasurableUCSCM.obsDist, hset, measureReal_iUnion_fintype' (M.μ₁.prod M.μ₂) _ hmeas hdisj,
        Fintype.sum_prod_type]
      simp only [ucForward]
      refine Finset.sum_congr rfl fun rZ _ => Finset.sum_congr rfl fun rY _ => ?_
      by_cases hcond : rZ x = z ∧ rY x = y
      · simp only [hcond, and_self, ↓reduceIte]
        by_cases h0 : α rZ * β rY = 0
        · have hle : (M.μ₁.prod M.μ₂).real
              (M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY}))) ≤ α rZ * β rY := by
            have hsub := measure_mono (μ := M.μ₁.prod M.μ₂)
              (Set.inter_subset_right (s := M.fX ⁻¹' {x}) (t := (M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY})))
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
    have hate_eq : ateOf β = δ := by
      have hmarg : ∀ x : Bool, M.μ₂.real { u₂ : M.U₂ | M.fY x u₂ = true } =
          ∑ rY : RespY Bool Bool, if rY x = true then β rY else 0 := by
        intro x
        have hset : { u₂ : M.U₂ | M.fY x u₂ = true } =
            ⋃ rY : RespY Bool Bool, if rY x = true then M.phiY ⁻¹' {rY} else ∅ := by
          ext u₂; simp only [Set.mem_setOf_eq, Set.mem_iUnion]
          constructor
          · intro hy
            refine ⟨M.phiY u₂, ?_⟩
            have hc : M.phiY u₂ x = true := hy
            rw [if_pos hc]; rfl
          · rintro ⟨rY, hu⟩
            split_ifs at hu with hc
            · change M.phiY u₂ = rY at hu
              rw [← hu] at hc; exact hc
            · exact False.elim hu
        have hdisj : Pairwise fun a b : RespY Bool Bool => Disjoint
            (if a x = true then M.phiY ⁻¹' {a} else ∅)
            (if b x = true then M.phiY ⁻¹' {b} else ∅) := by
          intro a b hab; rw [Set.disjoint_left]; intro u₂ ha hb
          split_ifs at ha
          · split_ifs at hb
            · exact hab (ha.symm.trans hb)
            · exact False.elim hb
          · exact False.elim ha
        have hmeas : ∀ rY : RespY Bool Bool, MeasurableSet (if rY x = true then M.phiY ⁻¹' {rY} else ∅) := by
          intro rY; split_ifs
          · exact M.measurableSet_phiY_preimage rY
          · exact MeasurableSet.empty
        rw [hset, measureReal_iUnion_fintype' M.μ₂ _ hmeas hdisj]
        refine Finset.sum_congr rfl fun rY _ => ?_
        split_ifs
        · rfl
        · exact measureReal_empty
      rw [← hate, MeasurableUCSCM.ate, ateOf, hmarg true, hmarg false]
    exact ⟨α, hα_mem, β, hβ_mem, q, hq_mem, hp_eq, hate_eq⟩
  · rintro ⟨α, hα, β, hβ, q, hq, rfl, hate_eq⟩
    let U₁ := RespZ Bool Bool × (RespZ Bool Bool × RespY Bool Bool → Bool)
    let U₂ := RespY Bool Bool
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
    let M : MeasurableUCSCM Bool Bool Bool := {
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
      measurable_fX := by letI : MeasurableSpace Bool := ⊤; exact Measurable.of_discrete
      measurable_fZ := fun _ => by letI : MeasurableSpace Bool := ⊤; exact Measurable.of_discrete
      measurable_fY := fun _ => by letI : MeasurableSpace Bool := ⊤; exact Measurable.of_discrete
    }
    refine ⟨M, ?_, ?_⟩
    · funext ⟨x, y, z⟩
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
          · rw [if_pos hmem, Set.indicator_of_mem (Set.mem_preimage.2 hmem), Pi.one_apply, mul_one]
          · rw [if_neg hmem, Set.indicator_of_notMem (fun h => hmem (Set.mem_preimage.1 h)), mul_zero]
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
          (∑ rZ : RespZ Bool Bool, ∑ g : (RespZ Bool Bool × RespY Bool Bool → Bool), ∑ rY : RespY Bool Bool,
            if g (rZ, rY) = x ∧ rZ x = z ∧ rY x = y then w₁ (rZ, g) * β rY else 0) =
          ∑ rZ : RespZ Bool Bool, ∑ rY : RespY Bool Bool, ∑ g : (RespZ Bool Bool × RespY Bool Bool → Bool),
            if g (rZ, rY) = x ∧ rZ x = z ∧ rY x = y then w₁ (rZ, g) * β rY else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap]
      simp only [ucForward]
      refine Finset.sum_congr rfl fun rZ _ => Finset.sum_congr rfl fun rY _ => ?_
      by_cases hcond : rZ x = z ∧ rY x = y
      · simp only [hcond, and_true, ↓reduceIte, w₁, condProdDist_apply]
        have hpull :
            (∑ g : (RespZ Bool Bool × RespY Bool Bool → Bool),
              if g (rZ, rY) = x then α rZ * piProdDist q g * β rY else 0) =
            α rZ * β rY * ∑ g ∈ Finset.univ.filter (fun g => g (rZ, rY) = x), piProdDist q g := by
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          split_ifs <;> ring
        rw [hpull, sum_piProdDist_eval_eq q (fun r => (hq r).2) (rZ, rY) x]
      · simp only [hcond, ↓reduceIte, and_false, Finset.sum_const_zero]
    · have hmarg : ∀ x : Bool, M.μ₂.real { u₂ : M.U₂ | M.fY x u₂ = true } =
          ∑ rY : RespY Bool Bool, if rY x = true then β rY else 0 := by
        intro x
        have hS : MeasurableSet { rY : RespY Bool Bool | rY x = true } :=
          Set.toFinite _ |>.measurableSet
        rw [measureReal_def]
        change ((simplexMeasure β) { rY : RespY Bool Bool | rY x = true }).toReal = _
        simp only [simplexMeasure, Measure.coe_finsetSum, Finset.sum_apply,
          Measure.smul_apply, smul_eq_mul]
        have hdir : ∀ rY : RespY Bool Bool,
            (Measure.dirac rY) { rY' : RespY Bool Bool | rY' x = true } =
              if rY x = true then 1 else 0 := by
          intro rY
          rw [Measure.dirac_apply' rY hS]
          by_cases hx : rY x = true
          · rw [if_pos hx, Set.indicator_of_mem (by exact hx), Pi.one_apply]
          · rw [if_neg hx, Set.indicator_of_notMem (by exact hx)]
        simp_rw [hdir]
        rw [ENNReal.toReal_sum (fun rY _ => by split_ifs <;> simp)]
        refine Finset.sum_congr rfl fun rY _ => ?_
        split_ifs
        · simp [ENNReal.toReal_ofReal (hβ.1 rY)]
        · simp
      rw [MeasurableUCSCM.ate, hmarg true, hmarg false, ← hate_eq, ateOf]

/-- **The identified set in four unknowns.** A value `δ` is compatible with `p` if and only if
there are `(a₀, a₁, b₀, s)` such that, with `b₁ = b₀ - δ`, the conditions of
`binary_UC_iff_5d_t_eliminated` hold. -/
theorem inUCModelATE_iff_4d_t_eliminated (p : BinCubeDist)
    (hp : p ∈ stdSimplex ℝ (Bool × Bool × Bool)) (δ : ℝ) :
    InUCModelATE p δ ↔
      ∃ a₀ a₁ b₀ s : ℝ,
        let b₁ := b₀ - δ
        0 ≤ s ∧ s ≤ a₀ ∧ s ≤ a₁ ∧ a₀ + a₁ - 1 ≤ s ∧
        max (0 : ℝ) (b₀ + b₁ - 1) ≤ min b₀ b₁ ∧
        (∀ U : Finset (Bool × Bool) × Finset (Bool × Bool),
          0 < cutW a₀ a₁ s U →
            cutW a₀ a₁ s U * max (0 : ℝ) (b₀ + b₁ - 1) ≤ cutR p a₀ a₁ b₀ b₁ s U) ∧
        (∀ U : Finset (Bool × Bool) × Finset (Bool × Bool),
          cutW a₀ a₁ s U < 0 →
            cutW a₀ a₁ s U * min b₀ b₁ ≤ cutR p a₀ a₁ b₀ b₁ s U) ∧
        (∀ U : Finset (Bool × Bool) × Finset (Bool × Bool),
          cutW a₀ a₁ s U = 0 → 0 ≤ cutR p a₀ a₁ b₀ b₁ s U) ∧
        (∀ U V : Finset (Bool × Bool) × Finset (Bool × Bool),
          0 < cutW a₀ a₁ s U → cutW a₀ a₁ s V < 0 →
            cutW a₀ a₁ s V * cutR p a₀ a₁ b₀ b₁ s U ≤
              cutW a₀ a₁ s U * cutR p a₀ a₁ b₀ b₁ s V) := by
  rw [inUCModelATE_iff_inUCBilinearATE]
  constructor
  · rintro ⟨α, hα, β, hβ, q, hq, hp_eq, hate⟩
    have hcuts : ∀ U₀ U₁ : Finset (Bool × Bool),
        ∑ yz₀ ∈ U₀, ∑ yz₁ ∈ U₁, α (mkRespZ yz₀.2 yz₁.2) * β (mkRespY yz₀.1 yz₁.1) ≤
          ∑ yz ∈ U₀, p (false, yz.1, yz.2) + ∑ yz ∈ U₁, p (true, yz.1, yz.2) := by
      have htr : ∃ q', (∀ r, q' r ∈ stdSimplex ℝ Bool) ∧ p = ucForward α β q' := ⟨q, hq, hp_eq⟩
      exact (binary_transport_iff_cuts p hp α hα β hβ).1 htr
    obtain ⟨a₀, a₁, s, _, _, hs0, hsa0, hsa1, hsum_a, rfl⟩ := exists_alphaOf_eq hα
    obtain ⟨b₀, b₁, t, _, _, ht0, htb0, htb1, hsum_b, rfl⟩ := exists_betaOf_eq hβ
    rw [ateOf_betaOf] at hate
    have hb1_eq : b₁ = b₀ - δ := by linarith
    subst hb1_eq
    have ht_mem : ∃ t : ℝ, max (0 : ℝ) (b₀ + (b₀ - δ) - 1) ≤ t ∧ t ≤ min b₀ (b₀ - δ) ∧
        ∀ U : Finset (Bool × Bool) × Finset (Bool × Bool),
          cutW a₀ a₁ s U * t ≤ cutR p a₀ a₁ b₀ (b₀ - δ) s U := by
      refine ⟨t, max_le ht0 hsum_b, le_min htb0 htb1, fun U => ?_⟩
      exact (cutBilinear_le_iff_cutW_cutR p a₀ a₁ b₀ (b₀ - δ) s t U).1 (hcuts U.1 U.2)
    rw [exists_Icc_linear_cuts_iff] at ht_mem
    exact ⟨a₀, a₁, b₀, s, hs0, hsa0, hsa1, hsum_a, ht_mem⟩
  · rintro ⟨a₀, a₁, b₀, s, hs0, hsa0, hsa1, hsum_a, htbds⟩
    rw [← exists_Icc_linear_cuts_iff] at htbds
    rcases htbds with ⟨t, ht_lo, ht_hi, htcuts⟩
    have hα : alphaOf a₀ a₁ s ∈ stdSimplex ℝ (RespZ Bool Bool) :=
      (alphaOf_mem_iff a₀ a₁ s).2 ⟨hs0, hsa0, hsa1, hsum_a⟩
    have hβ : betaOf b₀ (b₀ - δ) t ∈ stdSimplex ℝ (RespY Bool Bool) :=
      (betaOf_mem_iff b₀ (b₀ - δ) t).2
        ⟨le_trans (le_max_left _ _) ht_lo,
         le_trans ht_hi (min_le_left _ _),
         le_trans ht_hi (min_le_right _ _),
         le_trans (le_max_right _ _) ht_lo⟩
    have hcuts : ∀ U₀ U₁ : Finset (Bool × Bool),
        ∑ yz₀ ∈ U₀, ∑ yz₁ ∈ U₁,
          alphaOf a₀ a₁ s (mkRespZ yz₀.2 yz₁.2) * betaOf b₀ (b₀ - δ) t (mkRespY yz₀.1 yz₁.1) ≤
          ∑ yz ∈ U₀, p (false, yz.1, yz.2) + ∑ yz ∈ U₁, p (true, yz.1, yz.2) :=
      fun U₀ U₁ => (cutBilinear_le_iff_cutW_cutR p a₀ a₁ b₀ (b₀ - δ) s t (U₀, U₁)).2 (htcuts (U₀, U₁))
    obtain ⟨q, hq, hp_eq⟩ := (binary_transport_iff_cuts p hp _ hα _ hβ).2 hcuts
    exact ⟨alphaOf a₀ a₁ s, hα, betaOf b₀ (b₀ - δ) t, hβ, q, hq, hp_eq,
      (ateOf_betaOf b₀ (b₀ - δ) t).trans (by ring)⟩

/-- **Evans's bounds on the effect.** Every `δ` compatible with `p` is `b₀ - b₁` for some
`a₀, a₁, b₀, b₁` in `[0, 1]` satisfying the eight single-cell bounds. -/
theorem inUCModelATE_implies_evans {p : BinCubeDist}
    (hp : p ∈ stdSimplex ℝ (Bool × Bool × Bool)) {δ : ℝ} (hate : InUCModelATE p δ) :
    ∃ a₀ ∈ Set.Icc (0 : ℝ) 1, ∃ a₁ ∈ Set.Icc (0 : ℝ) 1,
    ∃ b₀ ∈ Set.Icc (0 : ℝ) 1, ∃ b₁ ∈ Set.Icc (0 : ℝ) 1,
      δ = b₀ - b₁ ∧
      p (false, false, false) ≤ a₀ * b₀ ∧
      p (false, false, true) ≤ (1 - a₀) * b₀ ∧
      p (false, true, false) ≤ a₀ * (1 - b₀) ∧
      p (false, true, true) ≤ (1 - a₀) * (1 - b₀) ∧
      p (true, false, false) ≤ a₁ * b₁ ∧
      p (true, false, true) ≤ (1 - a₁) * b₁ ∧
      p (true, true, false) ≤ a₁ * (1 - b₁) ∧
      p (true, true, true) ≤ (1 - a₁) * (1 - b₁) := by
  rw [inUCModelATE_iff_inUCBilinearATE] at hate
  rcases hate with ⟨α, hα, β, hβ, q, hq, hp_eq, rfl⟩
  have htr : ∃ q', (∀ r, q' r ∈ stdSimplex ℝ Bool) ∧ p = ucForward α β q' := ⟨q, hq, hp_eq⟩
  have hcuts := (binary_transport_iff_cuts p hp α hα β hβ).1 htr
  obtain ⟨a₀, a₁, s, ha₀, ha₁, _, _, _, _, rfl⟩ := exists_alphaOf_eq hα
  obtain ⟨b₀, b₁, t, hb₀, hb₁, _, _, _, _, rfl⟩ := exists_betaOf_eq hβ
  refine ⟨a₀, ha₀, a₁, ha₁, b₀, hb₀, b₁, hb₁, ateOf_betaOf b₀ b₁ t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | (let U₀ : Finset (Bool × Bool) := {(true, false), (false, true), (true, true)}
       have h := hcuts U₀ Finset.univ
       have hU0 : ∀ f : Bool × Bool → ℝ, ∑ yz ∈ U₀, f yz = f (true, false) + f (false, true) + f (true, true) := by
         intro f; dsimp [U₀]; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
       simp_rw [hU0] at h; simp only [Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk] at h
       ring_nf at h; have htot := hp.2; rw [sum_bool_triple] at htot; linarith)
    | (let U₀ : Finset (Bool × Bool) := {(false, false), (true, false), (true, true)}
       have h := hcuts U₀ Finset.univ
       have hU0 : ∀ f : Bool × Bool → ℝ, ∑ yz ∈ U₀, f yz = f (false, false) + f (true, false) + f (true, true) := by
         intro f; dsimp [U₀]; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
       simp_rw [hU0] at h; simp only [Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk] at h
       ring_nf at h; have htot := hp.2; rw [sum_bool_triple] at htot; linarith)
    | (let U₀ : Finset (Bool × Bool) := {(false, false), (false, true), (true, true)}
       have h := hcuts U₀ Finset.univ
       have hU0 : ∀ f : Bool × Bool → ℝ, ∑ yz ∈ U₀, f yz = f (false, false) + f (false, true) + f (true, true) := by
         intro f; dsimp [U₀]; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
       simp_rw [hU0] at h; simp only [Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk] at h
       ring_nf at h; have htot := hp.2; rw [sum_bool_triple] at htot; linarith)
    | (let U₀ : Finset (Bool × Bool) := {(false, false), (true, false), (false, true)}
       have h := hcuts U₀ Finset.univ
       have hU0 : ∀ f : Bool × Bool → ℝ, ∑ yz ∈ U₀, f yz = f (false, false) + f (true, false) + f (false, true) := by
         intro f; dsimp [U₀]; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
       simp_rw [hU0] at h; simp only [Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk] at h
       ring_nf at h; have htot := hp.2; rw [sum_bool_triple] at htot; linarith)
    | (let U₁ : Finset (Bool × Bool) := {(true, false), (false, true), (true, true)}
       have h := hcuts Finset.univ U₁
       have hU1 : ∀ f : Bool × Bool → ℝ, ∑ yz ∈ U₁, f yz = f (true, false) + f (false, true) + f (true, true) := by
         intro f; dsimp [U₁]; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
       simp_rw [hU1] at h; simp only [Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk] at h
       ring_nf at h; have htot := hp.2; rw [sum_bool_triple] at htot; linarith)
    | (let U₁ : Finset (Bool × Bool) := {(false, false), (true, false), (true, true)}
       have h := hcuts Finset.univ U₁
       have hU1 : ∀ f : Bool × Bool → ℝ, ∑ yz ∈ U₁, f yz = f (false, false) + f (true, false) + f (true, true) := by
         intro f; dsimp [U₁]; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
       simp_rw [hU1] at h; simp only [Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk] at h
       ring_nf at h; have htot := hp.2; rw [sum_bool_triple] at htot; linarith)
    | (let U₁ : Finset (Bool × Bool) := {(false, false), (false, true), (true, true)}
       have h := hcuts Finset.univ U₁
       have hU1 : ∀ f : Bool × Bool → ℝ, ∑ yz ∈ U₁, f yz = f (false, false) + f (false, true) + f (true, true) := by
         intro f; dsimp [U₁]; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
       simp_rw [hU1] at h; simp only [Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk] at h
       ring_nf at h; have htot := hp.2; rw [sum_bool_triple] at htot; linarith)
    | (let U₁ : Finset (Bool × Bool) := {(false, false), (true, false), (false, true)}
       have h := hcuts Finset.univ U₁
       have hU1 : ∀ f : Bool × Bool → ℝ, ∑ yz ∈ U₁, f yz = f (false, false) + f (true, false) + f (false, true) := by
         intro f; dsimp [U₁]; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
       simp_rw [hU1] at h; simp only [Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk] at h
       ring_nf at h; have htot := hp.2; rw [sum_bool_triple] at htot; linarith)

/-!
## A two-point identified set
-/

/-- The distribution `p4545` on the anti-diagonal face: `p(0,1,0) = 9/20`, `p(0,0,1) = 1/20`,
`p(1,1,0) = 1/20`, `p(1,0,1) = 9/20`, and zero elsewhere. -/
noncomputable def p4545 : BinCubeDist
  | (false, true, false) => 9 / 20
  | (false, false, true) => 1 / 20
  | (true, true, false) => 1 / 20
  | (true, false, true) => 9 / 20
  | _ => 0

lemma p4545_mem_stdSimplex : p4545 ∈ stdSimplex ℝ (Bool × Bool × Bool) := by
  refine ⟨fun xyz => ?_, ?_⟩
  · rcases xyz with ⟨x, y, z⟩
    cases x <;> cases y <;> cases z <;> norm_num [p4545]
  · rw [sum_bool_triple]
    norm_num [p4545]

/-- **The identified set of `p4545` is two points.** A value `δ` is the average treatment
effect of some UC model with observed distribution `p4545` if and only if `δ = -4/5` or
`δ = 0`. -/
theorem p4545_ate_iff (δ : ℝ) :
    InUCModelATE p4545 δ ↔ δ = -4 / 5 ∨ δ = 0 := by
  constructor
  · intro hate
    rw [inUCModelATE_iff_inUCBilinearATE] at hate
    rcases hate with ⟨α, hα, β, hβ, q, hq, hp_eq, rfl⟩
    have htr : ∃ q', (∀ r, q' r ∈ stdSimplex ℝ Bool) ∧ p4545 = ucForward α β q' := ⟨q, hq, hp_eq⟩
    have hcuts := (binary_transport_iff_cuts
      p4545 p4545_mem_stdSimplex α hα β hβ).1 htr
    have h24 := uc_orbit24_diag_le hcuts
    have hdiag : p4545 (false, false, false) + p4545 (false, true, true) +
        p4545 (true, false, false) + p4545 (true, true, true) = 0 := by norm_num [p4545]
    rw [hdiag] at h24
    have hterm_zero : ∀ r : Bool → Bool, α r * β r = 0 := by
      intro r
      have hnn : ∀ r' : Bool → Bool, 0 ≤ α r' * β r' := fun r' => mul_nonneg (hα.1 r') (hβ.1 r')
      have hle : α r * β r ≤ ∑ r' : Bool → Bool, α r' * β r' :=
        Finset.single_le_sum (fun r' _ => hnn r') (Finset.mem_univ r)
      exact le_antisymm (hle.trans h24) (hnn r)
    obtain ⟨a₀, a₁, s, ha₀, ha₁, hs0, hsa0, hsa1, hsum_a, rfl⟩ := exists_alphaOf_eq hα
    obtain ⟨b₀, b₁, t, hb₀, hb₁, ht0, htb0, htb1, hsum_b, rfl⟩ := exists_betaOf_eq hβ
    rw [ateOf_betaOf]
    have hz00 := hterm_zero (mkRespZ false false)
    have hz10 := hterm_zero (mkRespZ true false)
    have hz01 := hterm_zero (mkRespZ false true)
    have hz11 := hterm_zero (mkRespZ true true)
    have hmk : ∀ z₀ z₁ : Bool, mkRespZ z₀ z₁ = mkRespY z₀ z₁ := fun _ _ => rfl
    simp only [alphaOf_mk] at hz00 hz10 hz01 hz11
    simp only [hmk, betaOf_mk] at hz00 hz10 hz01 hz11
    -- Extract the 4 Evans inequalities from hcuts
    have h010 : (9 / 20 : ℝ) ≤ a₀ * (1 - b₀) := by
      let U₀ : Finset (Bool × Bool) := {(false, false), (false, true), (true, true)}
      have h := hcuts U₀ Finset.univ
      have hU0 : ∀ f : Bool × Bool → ℝ, ∑ yz ∈ U₀, f yz = f (false, false) + f (false, true) + f (true, true) := by
        intro f; dsimp [U₀]; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
      simp_rw [hU0] at h; simp only [Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk] at h
      ring_nf at h; norm_num [p4545] at h; linarith
    have h001 : (1 / 20 : ℝ) ≤ (1 - a₀) * b₀ := by
      let U₀ : Finset (Bool × Bool) := {(false, false), (true, false), (true, true)}
      have h := hcuts U₀ Finset.univ
      have hU0 : ∀ f : Bool × Bool → ℝ, ∑ yz ∈ U₀, f yz = f (false, false) + f (true, false) + f (true, true) := by
        intro f; dsimp [U₀]; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
      simp_rw [hU0] at h; simp only [Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk] at h
      ring_nf at h; norm_num [p4545] at h; linarith
    have h110 : (1 / 20 : ℝ) ≤ a₁ * (1 - b₁) := by
      let U₁ : Finset (Bool × Bool) := {(false, false), (false, true), (true, true)}
      have h := hcuts Finset.univ U₁
      have hU1 : ∀ f : Bool × Bool → ℝ, ∑ yz ∈ U₁, f yz = f (false, false) + f (false, true) + f (true, true) := by
        intro f; dsimp [U₁]; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
      simp_rw [hU1] at h; simp only [Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk] at h
      ring_nf at h; norm_num [p4545] at h; linarith
    have h101 : (9 / 20 : ℝ) ≤ (1 - a₁) * b₁ := by
      let U₁ : Finset (Bool × Bool) := {(false, false), (true, false), (true, true)}
      have h := hcuts Finset.univ U₁
      have hU1 : ∀ f : Bool × Bool → ℝ, ∑ yz ∈ U₁, f yz = f (false, false) + f (true, false) + f (true, true) := by
        intro f; dsimp [U₁]; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
      simp_rw [hU1] at h; simp only [Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk] at h
      ring_nf at h; norm_num [p4545] at h; linarith
    have ha₀_pos : 0 < a₀ := by
      by_contra hle; have : a₀ = 0 := le_antisymm (not_lt.1 hle) ha₀.1; rw [this, zero_mul] at h010; norm_num at h010
    have ha₁_pos : 0 < a₁ := by
      by_contra hle; have : a₁ = 0 := le_antisymm (not_lt.1 hle) ha₁.1; rw [this, zero_mul] at h110; norm_num at h110
    have hb0_pos : 0 < b₀ := by
      by_contra hle; have : b₀ = 0 := le_antisymm (not_lt.1 hle) hb₀.1; rw [this, mul_zero] at h001; norm_num at h001
    have hb1_pos : 0 < b₁ := by
      by_contra hle; have : b₁ = 0 := le_antisymm (not_lt.1 hle) hb₁.1; rw [this, mul_zero] at h101; norm_num at h101
    -- Split on the 4 zero products hz00, hz10, hz01, hz11:
    rcases mul_eq_zero.1 hz00 with hs_z | ht_z
    · -- s = 0 => a₁ - s = a₁ > 0 and a₀ - s = a₀ > 0, forcing b₁ = t and b₀ = t
      have hb0_t : b₀ - t = 0 := by
        rcases mul_eq_zero.1 hz01 with ha0_z | hb0_z
        · linarith
        · exact hb0_z
      have hb1_t : b₁ - t = 0 := by
        rcases mul_eq_zero.1 hz10 with ha1_z | hb1_z
        · linarith
        · exact hb1_z
      right; linarith
    · -- t = 0 => b₁ - t = b₁ > 0 and b₀ - t = b₀ > 0, forcing a₁ = s and a₀ = s
      have ha1_s : a₁ - s = 0 := by
        rcases mul_eq_zero.1 hz10 with ha1_z | hb1_z
        · exact ha1_z
        · linarith
      have ha0_s : a₀ - s = 0 := by
        rcases mul_eq_zero.1 hz01 with ha0_z | hb0_z
        · exact ha0_z
        · linarith
      rcases mul_eq_zero.1 hz11 with ha11_z | hb11_z
      · -- s = a₀ = a₁ = 1 => 1 - a₀ = 0, contradicting h001
        have ha0_1 : a₀ = 1 := by linarith
        rw [ha0_1, sub_self, zero_mul] at h001
        norm_num at h001
      · -- b₁ = 1 - b₀ and a₁ = a₀
        have hb₁_eq : b₁ = 1 - b₀ := by linarith
        have ha₁_eq : a₁ = a₀ := by linarith
        rw [ha₁_eq, hb₁_eq] at h110 h101
        have hb0_le : b₀ ≤ 1 / 10 := by nlinarith
        have hb0_ge : 1 / 10 ≤ b₀ := by nlinarith
        left; linarith
  · rintro (rfl | rfl)
    · -- Realize δ = -4/5 via α = (1/2, 0, 0, 1/2), β = (0, 9/10, 1/10, 0)
      rw [inUCModelATE_iff_inUCBilinearATE]
      let α := alphaOf (1 / 2) (1 / 2) (1 / 2)
      let β := betaOf (1 / 10) (9 / 10) 0
      let q : RespZ Bool Bool × RespY Bool Bool → Bool → ℝ := fun ⟨rZ, rY⟩ x =>
        if (rZ false = false ∧ rY false = true) ∨ (rZ false = true ∧ rY false = false)
        then (if x = false then 1 else 0)
        else (if x = true then 1 else 0)
      have hα : α ∈ stdSimplex ℝ (RespZ Bool Bool) := (alphaOf_mem_iff _ _ _).2 (by norm_num)
      have hβ : β ∈ stdSimplex ℝ (RespY Bool Bool) := (betaOf_mem_iff _ _ _).2 (by norm_num)
      have hq : ∀ r, q r ∈ stdSimplex ℝ Bool := by
        rintro ⟨rZ, rY⟩
        refine ⟨fun x => ?_, ?_⟩
        · dsimp [q]; split_ifs <;> norm_num
        · rw [Fintype.sum_bool]; dsimp [q]; split_ifs <;> norm_num
      refine ⟨α, hα, β, hβ, q, hq, funext fun ⟨x, y, z⟩ => ?_, ateOf_betaOf (1 / 10) (9 / 10) 0 |>.trans (by norm_num)⟩
      dsimp [ucForward]
      rw [← Equiv.sum_comp respZEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool]
      simp_rw [Fintype.sum_bool, ← Equiv.sum_comp respYEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [respZEquiv, respYEquiv, Equiv.coe_fn_symm_mk]
      dsimp [α, β]
      simp only [alphaOf_mk, betaOf_mk]
      cases x <;> cases y <;> cases z <;> simp [q, mkRespZ, mkRespY, p4545] <;> norm_num
    · -- Realize δ = 0 via α = (0, 1/10, 9/10, 0), β = (1/2, 0, 0, 1/2)
      rw [inUCModelATE_iff_inUCBilinearATE]
      let α := alphaOf (9 / 10) (1 / 10) 0
      let β := betaOf (1 / 2) (1 / 2) (1 / 2)
      let q : RespZ Bool Bool × RespY Bool Bool → Bool → ℝ := fun ⟨rZ, rY⟩ x =>
        if (rZ false = false ∧ rY false = true) ∨ (rZ false = true ∧ rY false = false)
        then (if x = false then 1 else 0)
        else (if x = true then 1 else 0)
      have hα : α ∈ stdSimplex ℝ (RespZ Bool Bool) := (alphaOf_mem_iff _ _ _).2 (by norm_num)
      have hβ : β ∈ stdSimplex ℝ (RespY Bool Bool) := (betaOf_mem_iff _ _ _).2 (by norm_num)
      have hq : ∀ r, q r ∈ stdSimplex ℝ Bool := by
        rintro ⟨rZ, rY⟩
        refine ⟨fun x => ?_, ?_⟩
        · dsimp [q]; split_ifs <;> norm_num
        · rw [Fintype.sum_bool]; dsimp [q]; split_ifs <;> norm_num
      refine ⟨α, hα, β, hβ, q, hq, funext fun ⟨x, y, z⟩ => ?_, ateOf_betaOf (1 / 2) (1 / 2) (1 / 2) |>.trans (by norm_num)⟩
      dsimp [ucForward]
      rw [← Equiv.sum_comp respZEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool]
      simp_rw [Fintype.sum_bool, ← Equiv.sum_comp respYEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [respZEquiv, respYEquiv, Equiv.coe_fn_symm_mk]
      dsimp [α, β]
      simp only [alphaOf_mk, betaOf_mk]
      cases x <;> cases y <;> cases z <;> simp [q, mkRespZ, mkRespY, p4545] <;> norm_num

/-- **UC is strictly sharper than Evans's bounds for the effect.** `p4545` is UC; Evans's
single-cell bounds allow the effect `δ = -2/5` (with `b₀ = 3/10`, `b₁ = 7/10`); but no UC
model with observed distribution `p4545` has effect `-2/5`. -/
theorem uc_ate_strictly_tighter_than_evans :
    InUCModel p4545 ∧
    (∃ a₀ ∈ Set.Icc (0 : ℝ) 1, ∃ a₁ ∈ Set.Icc (0 : ℝ) 1,
     ∃ b₀ ∈ Set.Icc (0 : ℝ) 1, ∃ b₁ ∈ Set.Icc (0 : ℝ) 1,
       b₀ - b₁ = -2 / 5 ∧
       p4545 (false, false, false) ≤ a₀ * b₀ ∧
       p4545 (false, false, true) ≤ (1 - a₀) * b₀ ∧
       p4545 (false, true, false) ≤ a₀ * (1 - b₀) ∧
       p4545 (false, true, true) ≤ (1 - a₀) * (1 - b₀) ∧
       p4545 (true, false, false) ≤ a₁ * b₁ ∧
       p4545 (true, false, true) ≤ (1 - a₁) * b₁ ∧
       p4545 (true, true, false) ≤ a₁ * (1 - b₁) ∧
       p4545 (true, true, true) ≤ (1 - a₁) * (1 - b₁)) ∧
    ¬ InUCModelATE p4545 (-2 / 5) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (p4545_ate_iff 0).2 (Or.inr rfl)
    rcases h with ⟨M, hp, _⟩
    exact ⟨M, hp⟩
  · refine ⟨4 / 5, by norm_num, 1 / 5, by norm_num, 3 / 10, by norm_num, 7 / 10, by norm_num,
      by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [p4545]
  · intro h
    rcases (p4545_ate_iff (-2 / 5)).1 h with h1 | h1 <;> norm_num at h1

end BinaryCubeATE

end UCConstraints
