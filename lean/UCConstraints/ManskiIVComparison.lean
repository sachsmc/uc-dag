/-
Copyright (c) 2026 Michael C. Sachs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UCConstraints.BinaryCubeATE

/-!
# Relation to the Manski and Balke–Pearl bounds

The unrelated confounding (UC) model sits strictly between two standard causal models on
the same three binary variables `(X, Y, Z)`:

* **The merged (Manski) model**, which collapses `(U₁, U₂)` into a single unrestricted
  unobserved variable `U` affecting `X`, `Y` and `Z`. It imposes no constraints on the
  observed distribution `p` (`inMergedModel_iff_mem_stdSimplex`), and its identified set for
  the average treatment effect is Manski's (1990) no-assumption interval
  `[manskiLower p, manskiUpper p]` (`inMergedModelATE_iff_manskiBounds`).
* **The binary instrumental-variable (IV) model**, obtained from UC by removing the edge
  `X → Z` so that `Z` is a function of `U₁` alone and therefore independent of `Y`'s
  response type. Its observed distributions satisfy Pearl's (1995) instrumental
  inequalities (`inIVModel_implies_pearlIV`), and its identified set for the effect is
  contained in the Balke–Pearl (1997) interval `[balkePearlLower p, balkePearlUpper p]`
  (`inIVModelATE_implies_balkePearl`).

Because removing `X → Z` restricts the UC model and merging `(U₁, U₂)` relaxes it, the
three models and their effect identified sets are nested:

`IV ⊂ UC ⊂ Merged (Manski)`.

Both inclusions of marginal models are strict (`inUCModel_pUCNotIV`,
`not_inIVModel_pUCNotIV`; `inMergedModel_pNotUC`, `not_inUCModel_pNotUC`).

The chapter also formalizes a full-support counterexample `pStar` showing that the
Balke–Pearl bounds are not valid under UC (`balkePearl_invalid_under_UC`):

* `pStar` is strictly positive on all eight cells and satisfies both of Pearl's
  instrumental inequalities strictly (both equal `9/10`), and in fact lies in the IV
  marginal model (`pStar_inIVModelATE_iff`). No test of the IV model can reject `pStar`.
* Under IV, the identified set at `pStar` is `[11/25, 16/25]` (`pStar_inIVModelATE_iff`),
  matching the Balke–Pearl interval (`pStar_balkePearl_eq`).
* Under UC, the identified set at `pStar` is the entire Manski interval `[-1/5, 4/5]`
  (`pStar_inUCModelATE_iff`), which contains the generating effect `δ = 0`. Thus the
  Balke–Pearl interval excludes the true UC effect even though `pStar` is interior to the
  IV marginal model.

In the R package's cell order `(p000, p100, p010, p110, p001, p101, p011, p111)`, `pStar`
is `(36, 1, 9, 4, 4, 9, 1, 36) / 100`.
-/

open MeasureTheory

namespace UCConstraints

section ManskiIVComparison

/-! ## The merged (Manski) model -/

/-- A merged structural causal model on binary `(X, Y, Z)` with a single unrestricted
unobserved probability space `(U, μ)` affecting `X`, `Y` and `Z`. -/
structure MeasurableMergedSCM where
  U : Type
  [instM : MeasurableSpace U]
  μ : Measure U
  [instP : IsProbabilityMeasure μ]
  fX : U → Bool
  fZ : Bool → U → Bool
  fY : Bool → U → Bool
  measurable_fX : @Measurable U Bool _ ⊤ fX
  measurable_fZ : ∀ x, @Measurable U Bool _ ⊤ (fZ x)
  measurable_fY : ∀ x, @Measurable U Bool _ ⊤ (fY x)

attribute [instance] MeasurableMergedSCM.instM MeasurableMergedSCM.instP

namespace MeasurableMergedSCM

/-- The observed distribution of a merged structural model. -/
noncomputable def obsDist (M : MeasurableMergedSCM) : BinCubeDist :=
  fun xyz => M.μ.real
    { u : M.U | M.fX u = xyz.1 ∧ M.fZ xyz.1 u = xyz.2.2 ∧ M.fY xyz.1 u = xyz.2.1 }

/-- The average treatment effect `P(Y(1) = 1) - P(Y(0) = 1)` of a merged structural
model. -/
noncomputable def ate (M : MeasurableMergedSCM) : ℝ :=
  M.μ.real { u : M.U | M.fY true u = true } -
  M.μ.real { u : M.U | M.fY false u = true }

end MeasurableMergedSCM

/-- `p` belongs to the merged marginal model. -/
def InMergedModel (p : BinCubeDist) : Prop :=
  ∃ M : MeasurableMergedSCM, p = M.obsDist

/-- `δ` is the average treatment effect of some merged structural model realizing `p`. -/
def InMergedModelATE (p : BinCubeDist) (δ : ℝ) : Prop :=
  ∃ M : MeasurableMergedSCM, p = M.obsDist ∧ M.ate = δ

/-- Manski's (1990) lower bound on the average treatment effect:
`-P(X = 0, Y = 1) - P(X = 1, Y = 0)`. -/
def manskiLower (p : BinCubeDist) : ℝ :=
  -(p (false, true, false) + p (false, true, true)) -
  (p (true, false, false) + p (true, false, true))

/-- Manski's (1990) upper bound on the average treatment effect:
`P(X = 0, Y = 0) + P(X = 1, Y = 1)`. -/
def manskiUpper (p : BinCubeDist) : ℝ :=
  (p (false, false, false) + p (false, false, true)) +
  (p (true, true, false) + p (true, true, true))

/-- Merging `(U₁, U₂)` into `U = U₁ × U₂` preserves the observed distribution and the
average treatment effect, so every UC effect is a merged-model effect. -/
theorem inUCModelATE_implies_inMergedModelATE {p : BinCubeDist} {δ : ℝ}
    (h : InUCModelATE p δ) : InMergedModelATE p δ := by
  rcases h with ⟨M, rfl, rfl⟩
  let M' : MeasurableMergedSCM := {
    U := M.U₁ × M.U₂
    μ := M.μ₁.prod M.μ₂
    fX := M.fX
    fZ := fun x u => M.fZ x u.1
    fY := fun x u => M.fY x u.2
    measurable_fX := M.measurable_fX
    measurable_fZ := fun x => (M.measurable_fZ x).comp measurable_fst
    measurable_fY := fun x => (M.measurable_fY x).comp measurable_snd
  }
  refine ⟨M', rfl, ?_⟩
  have hY : ∀ x : Bool,
      (M.μ₁.prod M.μ₂).real { u : M.U₁ × M.U₂ | M.fY x u.2 = true } =
      M.μ₂.real { u₂ : M.U₂ | M.fY x u₂ = true } := by
    intro x
    have hset : { u : M.U₁ × M.U₂ | M.fY x u.2 = true } =
        Set.univ ×ˢ { u₂ : M.U₂ | M.fY x u₂ = true } := by
      ext ⟨u₁, u₂⟩; simp
    rw [hset, measureReal_def, Measure.prod_prod, measure_univ, one_mul, measureReal_def]
  dsimp [MeasurableMergedSCM.ate, MeasurableUCSCM.ate, M']
  rw [hY true, hY false]

/-- Every UC distribution belongs to the merged marginal model. -/
theorem inUCModel_implies_inMergedModel {p : BinCubeDist} (h : InUCModel p) :
    InMergedModel p := by
  rcases h with ⟨M, rfl⟩
  rcases inUCModelATE_implies_inMergedModelATE ⟨M, rfl, rfl⟩ with ⟨M', hp, _⟩
  exact ⟨M', hp⟩

private lemma measureReal_iUnion_fintype_m {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (S : ι → Set Ω)
    (hS : ∀ i, MeasurableSet (S i)) (hdisj : Pairwise fun i j => Disjoint (S i) (S j)) :
    μ.real (⋃ i, S i) = ∑ i, μ.real (S i) := by
  rw [measureReal_def, measure_iUnion hdisj hS, ENNReal.tsum_toReal_eq]
  · simp [measureReal_def]
  · intro i; exact measure_ne_top μ (S i)

private lemma merged_obsDist_sum_z (M : MeasurableMergedSCM) (x y : Bool) :
    M.obsDist (x, y, false) + M.obsDist (x, y, true) =
    M.μ.real { u : M.U | M.fX u = x ∧ M.fY x u = y } := by
  have hS : ∀ z : Bool, MeasurableSet
      { u : M.U | M.fX u = x ∧ M.fZ x u = z ∧ M.fY x u = y } := by
    intro z
    exact (M.measurable_fX (t := {x}) (by trivial)).inter
      (((M.measurable_fZ x) (t := {z}) (by trivial)).inter
        ((M.measurable_fY x) (t := {y}) (by trivial)))
  have hdisj : Pairwise fun z₁ z₂ : Bool => Disjoint
      { u : M.U | M.fX u = x ∧ M.fZ x u = z₁ ∧ M.fY x u = y }
      { u : M.U | M.fX u = x ∧ M.fZ x u = z₂ ∧ M.fY x u = y } := by
    intro z₁ z₂ hne
    rw [Set.disjoint_left]
    intro u h₁ h₂
    exact hne (h₁.2.1.symm.trans h₂.2.1)
  have hunion : { u : M.U | M.fX u = x ∧ M.fY x u = y } =
      ⋃ z : Bool, { u : M.U | M.fX u = x ∧ M.fZ x u = z ∧ M.fY x u = y } := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    exact ⟨fun ⟨hx, hy⟩ => ⟨M.fZ x u, hx, rfl, hy⟩, fun ⟨_, hx, _, hy⟩ => ⟨hx, hy⟩⟩
  rw [hunion, measureReal_iUnion_fintype_m M.μ _ hS hdisj, Fintype.sum_bool]
  dsimp [MeasurableMergedSCM.obsDist]
  ring

private lemma merged_prob_y (M : MeasurableMergedSCM) (x : Bool) :
    M.obsDist (x, true, false) + M.obsDist (x, true, true) ≤
      M.μ.real { u : M.U | M.fY x u = true } ∧
    M.μ.real { u : M.U | M.fY x u = true } ≤
      1 - (M.obsDist (x, false, false) + M.obsDist (x, false, true)) := by
  rw [merged_obsDist_sum_z M x true, merged_obsDist_sum_z M x false]
  constructor
  · exact measureReal_mono (fun u hu => hu.2) (measure_ne_top M.μ _)
  · have hcompl : M.μ.real { u : M.U | M.fY x u = true } +
        M.μ.real { u : M.U | M.fY x u = false } = 1 := by
      have hunion : (Set.univ : Set M.U) =
          ⋃ y : Bool, { u : M.U | M.fY x u = y } := by
        ext u; simp
      have hdisj : Pairwise fun y₁ y₂ : Bool => Disjoint
          { u : M.U | M.fY x u = y₁ } { u : M.U | M.fY x u = y₂ } := by
        intro y₁ y₂ hne
        rw [Set.disjoint_left]
        intro u h₁ h₂
        exact hne (h₁.symm.trans h₂)
      have hsum := measureReal_iUnion_fintype_m M.μ
        (fun y : Bool => { u : M.U | M.fY x u = y })
        (fun y => M.measurable_fY x (t := {y}) (by trivial)) hdisj
      rw [← hunion, probReal_univ, Fintype.sum_bool] at hsum
      linarith
    have hle : M.μ.real { u : M.U | M.fX u = x ∧ M.fY x u = false } ≤
        M.μ.real { u : M.U | M.fY x u = false } :=
      measureReal_mono (fun u hu => hu.2) (measure_ne_top M.μ _)
    linarith

private lemma sum_binCubeDist (p : BinCubeDist) :
    (∑ c : Bool × Bool × Bool, p c) =
      p (false, false, false) + p (false, false, true) +
      p (false, true, false) + p (false, true, true) +
      p (true, false, false) + p (true, false, true) +
      p (true, true, false) + p (true, true, true) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

/-- **Manski's no-assumption bounds are sharp for the merged model.** For any distribution
`p` on the binary cube, `δ` is the average treatment effect of some merged structural model
with observed distribution `p` if and only if `manskiLower p ≤ δ ≤ manskiUpper p`. -/
theorem inMergedModelATE_iff_manskiBounds {p : BinCubeDist}
    (hp : p ∈ stdSimplex ℝ (Bool × Bool × Bool)) (δ : ℝ) :
    InMergedModelATE p δ ↔ manskiLower p ≤ δ ∧ δ ≤ manskiUpper p := by
  have hsum : p (false, false, false) + p (false, false, true) +
      p (false, true, false) + p (false, true, true) +
      p (true, false, false) + p (true, false, true) +
      p (true, true, false) + p (true, true, true) = 1 := by
    rw [← sum_binCubeDist]; exact hp.2
  constructor
  · rintro ⟨M, rfl, rfl⟩
    have h0 := merged_prob_y M false
    have h1 := merged_prob_y M true
    dsimp [MeasurableMergedSCM.ate, manskiLower, manskiUpper]
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    have hnn : ∀ c, 0 ≤ p c := hp.1
    -- Split the counterfactual probabilities on the unobserved arms using a convex weight
    -- λ ∈ [0, 1] interpolating between Manski's lower and upper bounds.
    let p00 := p (false, false, false) + p (false, false, true)
    let p01 := p (false, true, false) + p (false, true, true)
    let p10 := p (true, false, false) + p (true, false, true)
    let p11 := p (true, true, false) + p (true, true, true)
    -- Every cell c = (x, y, z) splits its mass between counterfactual outcome y_alt = 1
    -- (fraction λ) and y_alt = 0 (fraction 1 - λ), where:
    --   Y(1) = y when x = 1, and y_alt when x = 0;
    --   Y(0) = y when x = 0, and y_alt when x = 1.
    -- Wait: to maximize ATE we set Y(1) = 1 on X = 0 (weight λ) and Y(0) = 0 on X = 1
    -- (weight 1 - λ for Y(0) = 1), giving ATE = p11 + λ (p00 + p01) - (p01 + (1 - λ) (p10 + p11))
    --   = (λ - 1)(p10 + p11) + λ(p00 + p01) + p11 - p01
    --   = λ - p01 - p10 = manskiLower p + λ!
    let lam : ℝ := δ - manskiLower p
    have hlam0 : 0 ≤ lam := by dsimp [lam]; linarith
    have hlam1 : lam ≤ 1 := by
      dsimp [lam, manskiLower, manskiUpper] at hhi ⊢
      linarith
    let U := (Bool × Bool × Bool) × Bool
    letI : MeasurableSpace U := ⊤
    haveI : DiscreteMeasurableSpace U := ⟨fun _ => trivial⟩
    let w : U → ℝ := fun ⟨c, b⟩ => p c * (if b then lam else 1 - lam)
    have hw : w ∈ stdSimplex ℝ U := by
      refine ⟨fun ⟨c, b⟩ => ?_, ?_⟩
      · dsimp [w]
        refine mul_nonneg (hnn c) ?_
        split_ifs <;> linarith
      · dsimp [w]
        rw [Fintype.sum_prod_type]
        have hstep : ∀ c : Bool × Bool × Bool,
            (∑ b : Bool, p c * if b = true then lam else 1 - lam) = p c := by
          intro c
          rw [Fintype.sum_bool]
          simp only [↓reduceIte, Bool.false_eq_true]
          ring
        simp_rw [hstep]
        exact hp.2
    letI : IsProbabilityMeasure (simplexMeasure w) := simplexMeasure_isProbability hw
    let M : MeasurableMergedSCM := {
      U := U
      instM := ⊤
      μ := simplexMeasure w
      instP := simplexMeasure_isProbability hw
      fX := fun u => u.1.1
      fZ := fun _ u => u.1.2.2
      fY := fun x u => if x = u.1.1 then u.1.2.1 else (if x then u.2 else !u.2)
      measurable_fX := Measurable.of_discrete
      measurable_fZ := fun _ => Measurable.of_discrete
      measurable_fY := fun _ => Measurable.of_discrete
    }
    have hmeas_set : ∀ (P : U → Prop) [DecidablePred P],
        (simplexMeasure w).real { u : U | P u } =
        ∑ u : U, if P u then w u else 0 := by
      intro P _
      rw [measureReal_def, ← lintegral_indicator_one (by trivial : MeasurableSet { u : U | P u }),
        lintegral_simplexMeasure]
      have hterm : ∀ u : U,
          ENNReal.ofReal (w u) * Set.indicator { u : U | P u } 1 u =
          ENNReal.ofReal (if P u then w u else 0) := by
        intro u
        simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun u _ => hterm u]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => by split_ifs; exact hw.1 u; exact le_rfl),
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun u _ => by split_ifs; exact hw.1 u; exact le_rfl)]
    refine ⟨M, funext fun ⟨x, y, z⟩ => ?_, ?_⟩
    · dsimp [MeasurableMergedSCM.obsDist, M]
      rw [hmeas_set]
      dsimp only [U]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool]
      have hcell : ∀ c : Bool × Bool × Bool,
          (if c.1 = x ∧ c.2.2 = z ∧ (if x = c.1 then c.2.1 else if x then true else !true) = y
           then w (c, true) else 0) +
          (if c.1 = x ∧ c.2.2 = z ∧ (if x = c.1 then c.2.1 else if x then false else !false) = y
           then w (c, false) else 0) =
          if c = (x, y, z) then p c else 0 := by
        rintro ⟨cx, cy, cz⟩
        cases cx <;> cases cy <;> cases cz <;> cases x <;> cases y <;> cases z <;>
          simp [w] <;> ring
      simp_rw [hcell]
      simp
    · dsimp [MeasurableMergedSCM.ate, M]
      rw [hmeas_set, hmeas_set]
      dsimp only [U]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, w, lam, manskiLower]
      norm_num
      have hfactor :
          (p (true, true, true) *
              (δ - (-p (false, true, true) + -p (false, true, false) -
                (p (true, false, false) + p (true, false, true)))) +
            p (true, true, true) *
              (1 - (δ - (-p (false, true, true) + -p (false, true, false) -
                (p (true, false, false) + p (true, false, true))))) +
          (p (true, true, false) *
              (δ - (-p (false, true, true) + -p (false, true, false) -
                (p (true, false, false) + p (true, false, true)))) +
            p (true, true, false) *
              (1 - (δ - (-p (false, true, true) + -p (false, true, false) -
                (p (true, false, false) + p (true, false, true)))))) +
          (p (false, true, true) *
              (δ - (-p (false, true, true) + -p (false, true, false) -
                (p (true, false, false) + p (true, false, true)))) +
            p (false, true, false) *
              (δ - (-p (false, true, true) + -p (false, true, false) -
                (p (true, false, false) + p (true, false, true)))) +
          (p (false, false, true) *
              (δ - (-p (false, true, true) + -p (false, true, false) -
                (p (true, false, false) + p (true, false, true)))) +
            p (false, false, false) *
              (δ - (-p (false, true, true) + -p (false, true, false) -
                (p (true, false, false) + p (true, false, true)))))) -
          (p (true, true, true) *
              (1 - (δ - (-p (false, true, true) + -p (false, true, false) -
                (p (true, false, false) + p (true, false, true))))) +
            p (true, true, false) *
              (1 - (δ - (-p (false, true, true) + -p (false, true, false) -
                (p (true, false, false) + p (true, false, true))))) +
          (p (true, false, true) *
              (1 - (δ - (-p (false, true, true) + -p (false, true, false) -
                (p (true, false, false) + p (true, false, true))))) +
            p (true, false, false) *
              (1 - (δ - (-p (false, true, true) + -p (false, true, false) -
                (p (true, false, false) + p (true, false, true)))))) +
          (p (false, true, true) *
              (δ - (-p (false, true, true) + -p (false, true, false) -
                (p (true, false, false) + p (true, false, true)))) +
            p (false, true, true) *
              (1 - (δ - (-p (false, true, true) + -p (false, true, false) -
                (p (true, false, false) + p (true, false, true))))) +
          (p (false, true, false) *
              (δ - (-p (false, true, true) + -p (false, true, false) -
                (p (true, false, false) + p (true, false, true)))) +
            p (false, true, false) *
              (1 - (δ - (-p (false, true, true) + -p (false, true, false) -
                (p (true, false, false) + p (true, false, true))))))))) =
          (δ + p (false, true, false) + p (false, true, true) +
            p (true, false, false) + p (true, false, true)) *
            (p (false, false, false) + p (false, false, true) +
             p (false, true, false) + p (false, true, true) +
             p (true, false, false) + p (true, false, true) +
             p (true, true, false) + p (true, true, true)) -
          (p (false, true, false) + p (false, true, true) +
           p (true, false, false) + p (true, false, true)) := by ring
      rw [hfactor, hsum]
      ring

/-- The merged marginal model is saturated: it coincides with the whole probability
simplex. -/
theorem inMergedModel_iff_mem_stdSimplex (p : BinCubeDist) :
    InMergedModel p ↔ p ∈ stdSimplex ℝ (Bool × Bool × Bool) := by
  constructor
  · rintro ⟨M, rfl⟩
    refine ⟨fun _ => measureReal_nonneg, ?_⟩
    have hunion : (Set.univ : Set M.U) =
        ⋃ c : Bool × Bool × Bool,
          { u : M.U | M.fX u = c.1 ∧ M.fZ c.1 u = c.2.2 ∧ M.fY c.1 u = c.2.1 } := by
      ext u
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_setOf_eq, true_iff]
      exact ⟨(M.fX u, M.fY (M.fX u) u, M.fZ (M.fX u) u), rfl, rfl, rfl⟩
    have hS : ∀ c : Bool × Bool × Bool, MeasurableSet
        { u : M.U | M.fX u = c.1 ∧ M.fZ c.1 u = c.2.2 ∧ M.fY c.1 u = c.2.1 } := by
      rintro ⟨x, y, z⟩
      exact (M.measurable_fX (t := {x}) (by trivial)).inter
        (((M.measurable_fZ x) (t := {z}) (by trivial)).inter
          ((M.measurable_fY x) (t := {y}) (by trivial)))
    have hdisj : Pairwise fun c₁ c₂ : Bool × Bool × Bool => Disjoint
        { u : M.U | M.fX u = c₁.1 ∧ M.fZ c₁.1 u = c₁.2.2 ∧ M.fY c₁.1 u = c₁.2.1 }
        { u : M.U | M.fX u = c₂.1 ∧ M.fZ c₂.1 u = c₂.2.2 ∧ M.fY c₂.1 u = c₂.2.1 } := by
      rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ hne
      rw [Set.disjoint_left]
      intro u h₁ h₂
      apply hne
      have hx : x₁ = x₂ := h₁.1.symm.trans h₂.1
      subst hx
      exact Prod.ext rfl (Prod.ext (h₁.2.2.symm.trans h₂.2.2) (h₁.2.1.symm.trans h₂.2.1))
    have hsum := measureReal_iUnion_fintype_m M.μ _ hS hdisj
    rw [← hunion, probReal_univ] at hsum
    exact hsum.symm
  · intro hp
    have hle : manskiLower p ≤ manskiUpper p := by
      have hsum : p (false, false, false) + p (false, false, true) +
          p (false, true, false) + p (false, true, true) +
          p (true, false, false) + p (true, false, true) +
          p (true, true, false) + p (true, true, true) = 1 := by
        rw [← sum_binCubeDist]; exact hp.2
      dsimp [manskiLower, manskiUpper]
      linarith
    rcases (inMergedModelATE_iff_manskiBounds hp (manskiLower p)).2 ⟨le_rfl, hle⟩ with ⟨M, hM, _⟩
    exact ⟨M, hM⟩

/-- Every UC average treatment effect lies inside Manski's no-assumption interval. -/
theorem inUCModelATE_implies_manskiBounds {p : BinCubeDist} {δ : ℝ}
    (h : InUCModelATE p δ) : manskiLower p ≤ δ ∧ δ ≤ manskiUpper p := by
  have hm := inUCModelATE_implies_inMergedModelATE h
  have hp : p ∈ stdSimplex ℝ (Bool × Bool × Bool) :=
    (inMergedModel_iff_mem_stdSimplex p).1 ⟨hm.choose, hm.choose_spec.1⟩
  exact (inMergedModelATE_iff_manskiBounds hp δ).1 hm

/-! ## The binary IV model (UC without `X → Z`) -/

/-- A UC structural model is a binary IV model when `X` has no effect on `Z`: the
mechanism `fZ` ignores `x`, so `Z` is determined by `U₁` alone and is independent of
`(Y(0), Y(1))`. -/
def MeasurableUCSCM.isIV (M : MeasurableUCSCM Bool Bool Bool) : Prop :=
  ∀ x u₁, M.fZ x u₁ = M.fZ false u₁

/-- `p` belongs to the binary IV marginal model (UC without the edge `X → Z`). -/
def InIVModel (p : BinCubeDist) : Prop :=
  ∃ M : MeasurableUCSCM Bool Bool Bool, M.isIV ∧ p = M.obsDist

/-- `δ` is the average treatment effect of some binary IV structural model realizing `p`. -/
def InIVModelATE (p : BinCubeDist) (δ : ℝ) : Prop :=
  ∃ M : MeasurableUCSCM Bool Bool Bool, M.isIV ∧ p = M.obsDist ∧ M.ate = δ

/-- The response-type description of the binary IV model: `α` puts zero mass on the two
non-constant `Z`-response types `mkRespZ false true` and `mkRespZ true false`. -/
def InIVBilinearATE (p : BinCubeDist) (δ : ℝ) : Prop :=
  ∃ α ∈ stdSimplex ℝ (RespZ Bool Bool),
  ∃ β ∈ stdSimplex ℝ (RespY Bool Bool),
  ∃ q : RespZ Bool Bool × RespY Bool Bool → Bool → ℝ,
    α (mkRespZ false true) = 0 ∧ α (mkRespZ true false) = 0 ∧
    (∀ r, q r ∈ stdSimplex ℝ Bool) ∧ p = ucForward α β q ∧ ateOf β = δ

/-- Every binary IV model is a UC model (keeping the same observed distribution and
effect). -/
theorem inIVModelATE_implies_inUCModelATE {p : BinCubeDist} {δ : ℝ}
    (h : InIVModelATE p δ) : InUCModelATE p δ := by
  rcases h with ⟨M, _, hp, hδ⟩
  exact ⟨M, hp, hδ⟩

/-- Every IV marginal distribution is a UC marginal distribution. -/
theorem inIVModel_implies_inUCModel {p : BinCubeDist} (h : InIVModel p) :
    InUCModel p := by
  rcases h with ⟨M, _, hp⟩
  exact ⟨M, hp⟩

/-- **Response-type characterization of the binary IV model.** A pair `(p, δ)` is realized
by a measurable binary IV model (UC without `X → Z`) if and only if it is realized in
response types with `α` supported on the two constant `Z`-response types. -/
theorem inIVModelATE_iff_inIVBilinearATE {p : BinCubeDist} {δ : ℝ} :
    InIVModelATE p δ ↔ InIVBilinearATE p δ := by
  constructor
  · rintro ⟨M, hIV, rfl, rfl⟩
    let α : RespZ Bool Bool → ℝ := fun rZ => M.μ₁.real (M.phiZ ⁻¹' {rZ})
    let β : RespY Bool Bool → ℝ := fun rY => M.μ₂.real (M.phiY ⁻¹' {rY})
    let q : RespZ Bool Bool × RespY Bool Bool → Bool → ℝ := fun ⟨rZ, rY⟩ x =>
      if h : α rZ * β rY = 0 then (if x = false then 1 else 0)
      else (M.μ₁.prod M.μ₂).real
        (M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY}))) / (α rZ * β rY)
    have hα : α ∈ stdSimplex ℝ (RespZ Bool Bool) := by
      refine ⟨fun _ => measureReal_nonneg, ?_⟩
      have hunion : (Set.univ : Set M.U₁) = ⋃ rZ : RespZ Bool Bool, M.phiZ ⁻¹' {rZ} := by
        ext u₁; simp
      have hdisj : Pairwise fun r₁ r₂ : RespZ Bool Bool =>
          Disjoint (M.phiZ ⁻¹' {r₁}) (M.phiZ ⁻¹' {r₂}) := by
        intro r₁ r₂ hne
        rw [Set.disjoint_left]
        intro u₁ h₁ h₂
        exact hne (h₁.symm.trans h₂)
      have hsum := measureReal_iUnion_fintype_m M.μ₁ _ M.measurableSet_phiZ_preimage hdisj
      rw [← hunion, probReal_univ] at hsum
      exact hsum.symm
    have hβ : β ∈ stdSimplex ℝ (RespY Bool Bool) := by
      refine ⟨fun _ => measureReal_nonneg, ?_⟩
      have hunion : (Set.univ : Set M.U₂) = ⋃ rY : RespY Bool Bool, M.phiY ⁻¹' {rY} := by
        ext u₂; simp
      have hdisj : Pairwise fun r₁ r₂ : RespY Bool Bool =>
          Disjoint (M.phiY ⁻¹' {r₁}) (M.phiY ⁻¹' {r₂}) := by
        intro r₁ r₂ hne
        rw [Set.disjoint_left]
        intro u₂ h₁ h₂
        exact hne (h₁.symm.trans h₂)
      have hsum := measureReal_iUnion_fintype_m M.μ₂ _ M.measurableSet_phiY_preimage hdisj
      rw [← hunion, probReal_univ] at hsum
      exact hsum.symm
    have hα_nonconst : ∀ rZ : RespZ Bool Bool, rZ false ≠ rZ true → α rZ = 0 := by
      intro rZ hne
      have hempty : M.phiZ ⁻¹' {rZ} = ∅ := by
        ext u₁
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro hphi
        apply hne
        have h0 : M.fZ false u₁ = rZ false := congrFun hphi false
        have h1 : M.fZ true u₁ = rZ true := congrFun hphi true
        rw [← h0, ← h1, hIV true u₁]
      dsimp [α]; rw [hempty, measureReal_empty]
    have hα01 : α (mkRespZ false true) = 0 := hα_nonconst _ (by decide)
    have hα10 : α (mkRespZ true false) = 0 := hα_nonconst _ (by decide)
    have hq : ∀ r, q r ∈ stdSimplex ℝ Bool := by
      rintro ⟨rZ, rY⟩
      by_cases h0 : α rZ * β rY = 0
      · refine ⟨fun x => ?_, ?_⟩
        · dsimp [q]; rw [if_pos h0]; split_ifs <;> norm_num
        · rw [Fintype.sum_bool]; dsimp [q]; simp [h0]
      · have hpos : 0 < α rZ * β rY :=
          lt_of_le_of_ne (mul_nonneg (hα.1 rZ) (hβ.1 rY)) (Ne.symm h0)
        refine ⟨fun x => ?_, ?_⟩
        · dsimp [q]; rw [if_neg h0]
          exact div_nonneg measureReal_nonneg hpos.le
        · simp only [q, dif_neg h0]
          have hdiv :
              (∑ x : Bool, (M.μ₁.prod M.μ₂).real
                (M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY}))) / (α rZ * β rY)) =
              (∑ x : Bool, (M.μ₁.prod M.μ₂).real
                (M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY})))) / (α rZ * β rY) := by
            simp only [Fintype.sum_bool, add_div]
          rw [hdiv]
          have hunion : (M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY}) =
              ⋃ x : Bool, M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY})) := by
            ext u; simp
          have hmeas : ∀ x : Bool, MeasurableSet
              (M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY}))) := fun x =>
            (M.measurableSet_fX_preimage x).inter
              ((M.measurableSet_phiZ_preimage rZ).prod (M.measurableSet_phiY_preimage rY))
          have hdisj : Pairwise fun x₁ x₂ : Bool => Disjoint
              (M.fX ⁻¹' {x₁} ∩ ((M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY})))
              (M.fX ⁻¹' {x₂} ∩ ((M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY}))) := by
            intro x₁ x₂ hne
            rw [Set.disjoint_left]
            intro u h₁ h₂
            exact hne (h₁.1.symm.trans h₂.1)
          have hsum := measureReal_iUnion_fintype_m (M.μ₁.prod M.μ₂) _ hmeas hdisj
          rw [← hunion, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul] at hsum
          rw [← hsum]; exact div_self h0
    have hobs : M.obsDist = ucForward α β q := by
      funext ⟨x, y, z⟩
      have hset : { u : M.U₁ × M.U₂ | M.fX u = x ∧ M.fZ x u.1 = z ∧ M.fY x u.2 = y } =
          ⋃ r : RespZ Bool Bool × RespY Bool Bool,
            if r.1 x = z ∧ r.2 x = y
            then M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {r.1}) ×ˢ (M.phiY ⁻¹' {r.2})) else ∅ := by
        ext ⟨u₁, u₂⟩
        simp only [Set.mem_setOf_eq, Set.mem_iUnion]
        constructor
        · rintro ⟨hx, hz, hy⟩
          refine ⟨(M.phiZ u₁, M.phiY u₂), ?_⟩
          simp [MeasurableUCSCM.phiZ, MeasurableUCSCM.phiY, hx, hz, hy]
        · rintro ⟨⟨rZ, rY⟩, hu⟩
          split_ifs at hu with hcond
          · rcases hu with ⟨hx, hZ, hY⟩
            have hZ' : M.phiZ u₁ = rZ := hZ
            have hY' : M.phiY u₂ = rY := hY
            exact ⟨hx, by rw [← hcond.1, ← hZ']; rfl, by rw [← hcond.2, ← hY']; rfl⟩
          · exact False.elim hu
      have hdisj : Pairwise fun r₁ r₂ : RespZ Bool Bool × RespY Bool Bool => Disjoint
          (if r₁.1 x = z ∧ r₁.2 x = y
           then M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {r₁.1}) ×ˢ (M.phiY ⁻¹' {r₁.2})) else ∅)
          (if r₂.1 x = z ∧ r₂.2 x = y
           then M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {r₂.1}) ×ˢ (M.phiY ⁻¹' {r₂.2})) else ∅) := by
        intro r₁ r₂ hne
        rw [Set.disjoint_left]
        intro u ha hb
        split_ifs at ha with h₁
        · split_ifs at hb with h₂
          · apply hne
            exact Prod.ext (ha.2.1.symm.trans hb.2.1) (ha.2.2.symm.trans hb.2.2)
          · exact False.elim hb
        · exact False.elim ha
      have hmeas : ∀ r : RespZ Bool Bool × RespY Bool Bool, MeasurableSet
          (if r.1 x = z ∧ r.2 x = y
           then M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {r.1}) ×ˢ (M.phiY ⁻¹' {r.2})) else ∅) := by
        intro ⟨rZ, rY⟩
        split_ifs
        · exact (M.measurableSet_fX_preimage x).inter
            ((M.measurableSet_phiZ_preimage rZ).prod (M.measurableSet_phiY_preimage rY))
        · exact MeasurableSet.empty
      rw [MeasurableUCSCM.obsDist, hset,
        measureReal_iUnion_fintype_m (M.μ₁.prod M.μ₂) _ hmeas hdisj, Fintype.sum_prod_type]
      simp only [ucForward]
      refine Finset.sum_congr rfl fun rZ _ => Finset.sum_congr rfl fun rY _ => ?_
      by_cases hcond : rZ x = z ∧ rY x = y
      · simp only [hcond, and_self, ↓reduceIte]
        by_cases h0 : α rZ * β rY = 0
        · have hle : (M.μ₁.prod M.μ₂).real
              (M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY}))) ≤ α rZ * β rY := by
            have hsub := measure_mono (μ := M.μ₁.prod M.μ₂)
              (Set.inter_subset_right (s := M.fX ⁻¹' {x})
                (t := (M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY})))
            have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hsub
            rw [Measure.prod_prod, ENNReal.toReal_mul] at hreal
            exact hreal
          have hzero : (M.μ₁.prod M.μ₂).real
              (M.fX ⁻¹' {x} ∩ ((M.phiZ ⁻¹' {rZ}) ×ˢ (M.phiY ⁻¹' {rY}))) = 0 :=
            le_antisymm (hle.trans h0.le) measureReal_nonneg
          rw [hzero, h0, zero_mul]
        · dsimp [q]; rw [if_neg h0, mul_div_cancel₀ _ h0]
      · simp only [hcond, ↓reduceIte, measureReal_empty]
    have hate : ateOf β = M.ate := by
      have hterm : ∀ x : Bool,
          (∑ rY : RespY Bool Bool, if rY x = true then β rY else 0) =
          M.μ₂.real { u₂ : M.U₂ | M.fY x u₂ = true } := by
        intro x
        have hset : { u₂ : M.U₂ | M.fY x u₂ = true } =
            ⋃ rY : RespY Bool Bool, if rY x = true then M.phiY ⁻¹' {rY} else ∅ := by
          ext u₂
          simp only [Set.mem_setOf_eq, Set.mem_iUnion]
          constructor
          · intro hy; exact ⟨M.phiY u₂, by simp [MeasurableUCSCM.phiY, hy]⟩
          · rintro ⟨rY, hu⟩
            split_ifs at hu with hrY
            · have hEq : M.phiY u₂ = rY := hu
              rw [← hrY, ← hEq]; rfl
            · exact False.elim hu
        have hmeas : ∀ rY : RespY Bool Bool, MeasurableSet
            (if rY x = true then M.phiY ⁻¹' {rY} else ∅) := by
          intro rY; split_ifs; exact M.measurableSet_phiY_preimage rY; exact MeasurableSet.empty
        have hdisj : Pairwise fun r₁ r₂ : RespY Bool Bool => Disjoint
            (if r₁ x = true then M.phiY ⁻¹' {r₁} else ∅)
            (if r₂ x = true then M.phiY ⁻¹' {r₂} else ∅) := by
          intro r₁ r₂ hne
          rw [Set.disjoint_left]
          intro u₂ h₁ h₂
          split_ifs at h₁ with hr₁
          · split_ifs at h₂ with hr₂
            · exact hne (h₁.symm.trans h₂)
            · exact False.elim h₂
          · exact False.elim h₁
        rw [hset, measureReal_iUnion_fintype_m M.μ₂ _ hmeas hdisj]
        refine Finset.sum_congr rfl fun rY _ => ?_
        split_ifs <;> simp [β]
      dsimp [ateOf, MeasurableUCSCM.ate]
      rw [hterm true, hterm false]
    exact ⟨α, hα, β, hβ, q, hα01, hα10, hq, hobs, hate⟩
  · rintro ⟨α, hα, β, hβ, q, hα01, hα10, hq, rfl, rfl⟩
    -- Build a finite IV structural model with U₁ = Bool × ((Bool × RespY) → Bool),
    -- so fZ x u₁ = u₁.1 ignores x.
    let αZ : Bool → ℝ := fun z => α (mkRespZ z z)
    have hαZ : αZ ∈ stdSimplex ℝ Bool := by
      refine ⟨fun z => hα.1 (mkRespZ z z), ?_⟩
      have htot := hα.2
      rw [← Equiv.sum_comp respZEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool] at htot
      simp_rw [Fintype.sum_bool] at htot
      simp only [respZEquiv, Equiv.coe_fn_symm_mk] at htot
      rw [Fintype.sum_bool]
      dsimp [αZ]
      linarith
    let qZ : Bool × RespY Bool Bool → Bool → ℝ := fun ⟨z, rY⟩ => q (mkRespZ z z, rY)
    have hqZ : ∀ r, qZ r ∈ stdSimplex ℝ Bool := fun ⟨z, rY⟩ => hq (mkRespZ z z, rY)
    let U₁ := Bool × (Bool × RespY Bool Bool → Bool)
    let U₂ := RespY Bool Bool
    letI : MeasurableSpace U₁ := ⊤
    letI : MeasurableSpace U₂ := ⊤
    haveI : DiscreteMeasurableSpace U₁ := ⟨fun _ => trivial⟩
    haveI : DiscreteMeasurableSpace U₂ := ⟨fun _ => trivial⟩
    let w₁ : U₁ → ℝ := condProdDist αZ (fun _ => piProdDist qZ)
    have hw₁ : w₁ ∈ stdSimplex ℝ U₁ :=
      condProdDist_mem_stdSimplex αZ (fun _ => piProdDist qZ) hαZ
        (fun _ => piProdDist_mem_stdSimplex qZ hqZ)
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
      fX := fun u => u.1.2 (u.1.1, u.2)
      fZ := fun _ u => u.1
      fY := fun x rY => rY x
      measurable_fX := Measurable.of_discrete
      measurable_fZ := fun _ => Measurable.of_discrete
      measurable_fY := fun _ => Measurable.of_discrete
    }
    have hIV : M.isIV := fun _ _ => rfl
    refine ⟨M, hIV, funext fun ⟨x, y, z⟩ => ?_, ?_⟩
    · dsimp [MeasurableUCSCM.obsDist, M]
      rw [measureReal_def,
        ← lintegral_indicator_one (MeasurableSet.of_discrete),
        MeasureTheory.lintegral_prod _ Measurable.of_discrete.aemeasurable]
      simp_rw [lintegral_simplexMeasure]
      have hinner : ∀ u₁ : U₁,
          ∑ rY : U₂, ENNReal.ofReal (β rY) *
            Set.indicator { u : U₁ × U₂ | u.1.2 (u.1.1, u.2) = x ∧ u.1.1 = z ∧ u.2 x = y }
              1 (u₁, rY) =
          ∑ rY : U₂,
            if u₁.2 (u₁.1, rY) = x ∧ u₁.1 = z ∧ rY x = y
            then ENNReal.ofReal (β rY) else 0 := by
        intro u₁
        refine Finset.sum_congr rfl fun rY _ => ?_
        simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun u₁ _ => by rw [hinner u₁]]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hreal : ∀ rY : U₂,
          ∑ u₁ : U₁, ENNReal.ofReal (w₁ u₁) *
            (if u₁.2 (u₁.1, rY) = x ∧ u₁.1 = z ∧ rY x = y then ENNReal.ofReal (β rY) else 0) =
          ENNReal.ofReal (if rY x = y then αZ z * β rY * qZ (z, rY) x else 0) := by
        intro rY
        by_cases hy : rY x = y
        · simp only [hy, and_true, ↓reduceIte]
          have h1 : ∀ u₁ : U₁,
              ENNReal.ofReal (w₁ u₁) *
                (if u₁.2 (u₁.1, rY) = x ∧ u₁.1 = z then ENNReal.ofReal (β rY) else 0) =
              ENNReal.ofReal (if u₁.1 = z ∧ u₁.2 (z, rY) = x then w₁ u₁ * β rY else 0) := by
            intro ⟨z', g⟩
            by_cases hc : z' = z ∧ g (z, rY) = x
            · rcases hc with ⟨rfl, hg⟩
              simp [hg, ENNReal.ofReal_mul (hw₁.1 _)]
            · have hc' : ¬ (g (z', rY) = x ∧ z' = z) := fun ⟨hg, hz'⟩ => hc ⟨hz', hz' ▸ hg⟩
              simp [hc, hc']
          simp_rw [h1]
          rw [← ENNReal.ofReal_sum_of_nonneg (fun u₁ _ => by
            split_ifs
            · exact mul_nonneg (hw₁.1 u₁) (hβ.1 rY)
            · exact le_rfl)]
          congr 1
          rw [Fintype.sum_prod_type]
          have hgz : ∀ z' : Bool,
              (∑ g : Bool × RespY Bool Bool → Bool,
                if z' = z ∧ g (z, rY) = x then w₁ (z', g) * β rY else 0) =
              if z' = z then αZ z * β rY * qZ (z, rY) x else 0 := by
            intro z'
            by_cases hz' : z' = z
            · rw [hz']
              simp only [true_and, ↓reduceIte]
              have hfact : ∀ g : Bool × RespY Bool Bool → Bool,
                  (if g (z, rY) = x then w₁ (z, g) * β rY else 0) =
                  (αZ z * β rY) * (if g (z, rY) = x then piProdDist qZ g else 0) := by
                intro g
                dsimp [w₁, condProdDist]
                split_ifs <;> ring
              simp_rw [hfact, ← Finset.mul_sum]
              rw [← Finset.sum_filter, sum_piProdDist_eval_eq qZ (fun r => (hqZ r).2) (z, rY) x]
            · simp [hz']
          simp_rw [hgz]
          simp
        · simp [hy]
      simp_rw [hreal]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun rY _ => by
        split_ifs
        · exact mul_nonneg (mul_nonneg (hαZ.1 z) (hβ.1 rY)) ((hqZ (z, rY)).1 x)
        · exact le_rfl),
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun rY _ => by
          split_ifs
          · exact mul_nonneg (mul_nonneg (hαZ.1 z) (hβ.1 rY)) ((hqZ (z, rY)).1 x)
          · exact le_rfl)]
      dsimp [ucForward]
      rw [← Equiv.sum_comp respZEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool]
      simp_rw [Fintype.sum_bool]
      simp only [respZEquiv, Equiv.coe_fn_symm_mk]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun rY _ => ?_
      rw [hα01, hα10]
      cases x <;> cases z <;> simp [αZ, qZ, mkRespZ]
    · have hterm : ∀ x : Bool,
          (simplexMeasure β).real { rY : RespY Bool Bool | rY x = true } =
          ∑ rY : RespY Bool Bool, if rY x = true then β rY else 0 := by
        intro x
        rw [measureReal_def,
          ← lintegral_indicator_one (by trivial : MeasurableSet _),
          lintegral_simplexMeasure]
        have h1 : ∀ rY : RespY Bool Bool,
            ENNReal.ofReal (β rY) *
              Set.indicator { rY : RespY Bool Bool | rY x = true } 1 rY =
            ENNReal.ofReal (if rY x = true then β rY else 0) := by
          intro rY
          simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
          split_ifs <;> simp
        rw [Finset.sum_congr rfl fun rY _ => h1 rY]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun rY _ => by split_ifs; exact hβ.1 rY; exact le_rfl),
          ENNReal.toReal_ofReal (Finset.sum_nonneg fun rY _ => by split_ifs; exact hβ.1 rY; exact le_rfl)]
      dsimp [MeasurableUCSCM.ate, ateOf, M]
      rw [hterm true, hterm false]

/-! ## Pearl's instrumental inequalities and the Balke–Pearl bounds -/

/-- Marginal probability `P(Z = z)` of `p`. -/
def zProb (p : BinCubeDist) (z : Bool) : ℝ :=
  p (false, false, z) + p (false, true, z) + p (true, false, z) + p (true, true, z)

/-- Conditional probability `P(X = x, Y = y | Z = z)`. -/
noncomputable def condXYGivenZ (p : BinCubeDist) (x y z : Bool) : ℝ :=
  p (x, y, z) / zProb p z

/-- Pearl's (1995) instrumental inequality sum at treatment `x`:
`max_z P(X = x, Y = 0 | Z = z) + max_z P(X = x, Y = 1 | Z = z)`. -/
noncomputable def pearlIVInequality (p : BinCubeDist) (x : Bool) : ℝ :=
  max (condXYGivenZ p x false false) (condXYGivenZ p x false true) +
  max (condXYGivenZ p x true false) (condXYGivenZ p x true true)

/-- The Balke–Pearl (1997) sharp lower bound on the average treatment effect for the binary
IV model: the maximum of the eight linear functions of `P(X = x, Y = y | Z = z)`. -/
noncomputable def balkePearlLower (p : BinCubeDist) : ℝ :=
  let P (y x z : Bool) := condXYGivenZ p x y z
  max
    (max
      (max (P true true true + P false false false - 1)
           (P true true false + P false false true - 1))
      (max (P true true false - P true true true - P true false true - P false true false - P true false false)
           (P true true true - P true true false - P true false false - P false true true - P true false true)))
    (max
      (max (-P false true true - P true false true)
           (-P false true false - P true false false))
      (max (P false false true - P false true true - P true false true - P false true false - P false false false)
           (P false false false - P false true false - P true false false - P false true true - P false false true)))

/-- The Balke–Pearl (1997) sharp upper bound on the average treatment effect for the binary
IV model: the minimum of the eight linear functions of `P(X = x, Y = y | Z = z)`. -/
noncomputable def balkePearlUpper (p : BinCubeDist) : ℝ :=
  let P (y x z : Bool) := condXYGivenZ p x y z
  min
    (min
      (min (1 - P false true true - P true false false)
           (1 - P false true false - P true false true))
      (min (-P false true false + P false true true + P false false true + P true true false + P false false false)
           (-P false true true + P true true true + P false false true + P false true false + P false false false)))
    (min
      (min (P true true true + P false false true)
           (P true true false + P false false false))
      (min (-P true false true + P true true true + P false false true + P true true false + P true false false)
           (-P true false false + P true true false + P false false false + P true true true + P true false true)))

/-- Helper: under an IV response-type model with positive `P(Z = 0)` and `P(Z = 1)`,
define `Q rY x z := β rY * q (mkRespZ z z, rY) x`. Its cell sums give `P(X = x, Y = y | Z = z)`
and its sums over `x` equal `β rY` for both `z = 0` and `z = 1`. -/
private lemma iv_bilinear_Q {p : BinCubeDist} {α : RespZ Bool Bool → ℝ}
    {β : RespY Bool Bool → ℝ} {q : RespZ Bool Bool × RespY Bool Bool → Bool → ℝ}
    (_hα : α ∈ stdSimplex ℝ (RespZ Bool Bool))
    (hβ : β ∈ stdSimplex ℝ (RespY Bool Bool))
    (hα01 : α (mkRespZ false true) = 0) (hα10 : α (mkRespZ true false) = 0)
    (hq : ∀ r, q r ∈ stdSimplex ℝ Bool)
    (hp : p = ucForward α β q)
    (hz0 : 0 < zProb p false) (hz1 : 0 < zProb p true) :
    ∃ Q : RespY Bool Bool → Bool → Bool → ℝ,
      (∀ rY x z, 0 ≤ Q rY x z) ∧
      (∀ rY z, Q rY false z + Q rY true z = β rY) ∧
      (∀ x y z, (∑ rY : RespY Bool Bool, if rY x = y then Q rY x z else 0) =
        condXYGivenZ p x y z) := by
  let Q : RespY Bool Bool → Bool → Bool → ℝ := fun rY x z => β rY * q (mkRespZ z z, rY) x
  have hcell : ∀ x y z : Bool,
      p (x, y, z) = α (mkRespZ z z) * ∑ rY : RespY Bool Bool, if rY x = y then Q rY x z else 0 := by
    intro x y z
    rw [hp]
    dsimp [ucForward, Q]
    rw [← Equiv.sum_comp respZEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    simp_rw [Fintype.sum_bool]
    simp only [respZEquiv, Equiv.coe_fn_symm_mk, hα01, hα10]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun rY _ => ?_
    cases x <;> cases z <;> simp [mkRespZ] <;> split_ifs <;> ring
  have hQ_sum : ∀ rY z, Q rY false z + Q rY true z = β rY := by
    intro rY z
    dsimp [Q]
    have hqs := (hq (mkRespZ z z, rY)).2
    rw [Fintype.sum_bool] at hqs
    calc β rY * q (mkRespZ z z, rY) false + β rY * q (mkRespZ z z, rY) true
        = β rY * (q (mkRespZ z z, rY) true + q (mkRespZ z z, rY) false) := by ring
      _ = β rY * 1 := by rw [hqs]
      _ = β rY := mul_one _
  have hz_eq : ∀ z : Bool, zProb p z = α (mkRespZ z z) := by
    intro z
    dsimp [zProb]
    rw [hcell false false z, hcell false true z, hcell true false z, hcell true true z]
    have hsum1 :
        (∑ rY : RespY Bool Bool, if rY false = false then Q rY false z else 0) +
        (∑ rY : RespY Bool Bool, if rY false = true then Q rY false z else 0) +
        (∑ rY : RespY Bool Bool, if rY true = false then Q rY true z else 0) +
        (∑ rY : RespY Bool Bool, if rY true = true then Q rY true z else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hterm : ∀ rY : RespY Bool Bool,
          (if rY false = false then Q rY false z else 0) +
          (if rY false = true then Q rY false z else 0) +
          (if rY true = false then Q rY true z else 0) +
          (if rY true = true then Q rY true z else 0) = β rY := by
        intro rY
        have := hQ_sum rY z
        cases h0 : rY false <;> cases h1 : rY true <;> simp <;> linarith
      simp_rw [hterm]
      exact hβ.2
    calc α (mkRespZ z z) * (∑ rY, if rY false = false then Q rY false z else 0) +
         α (mkRespZ z z) * (∑ rY, if rY false = true then Q rY false z else 0) +
         α (mkRespZ z z) * (∑ rY, if rY true = false then Q rY true z else 0) +
         α (mkRespZ z z) * (∑ rY, if rY true = true then Q rY true z else 0)
        = α (mkRespZ z z) *
          ((∑ rY, if rY false = false then Q rY false z else 0) +
           (∑ rY, if rY false = true then Q rY false z else 0) +
           (∑ rY, if rY true = false then Q rY true z else 0) +
           (∑ rY, if rY true = true then Q rY true z else 0)) := by ring
      _ = α (mkRespZ z z) * 1 := by rw [hsum1]
      _ = α (mkRespZ z z) := mul_one _
  refine ⟨Q, fun rY x z => mul_nonneg (hβ.1 rY) ((hq (mkRespZ z z, rY)).1 x), hQ_sum, ?_⟩
  intro x y z
  have hαpos : α (mkRespZ z z) ≠ 0 := by
    rw [← hz_eq z]
    cases z
    · exact ne_of_gt hz0
    · exact ne_of_gt hz1
  dsimp [condXYGivenZ]
  rw [hz_eq z, hcell x y z, mul_div_cancel_left₀ _ hαpos]

/-- **Pearl's (1995) instrumental inequalities.** Every binary IV distribution with
`0 < P(Z = 0)` and `0 < P(Z = 1)` satisfies `pearlIVInequality p x ≤ 1` for both `x = 0`
and `x = 1`. -/
theorem inIVModel_implies_pearlIV {p : BinCubeDist}
    (h : InIVModel p) (hz0 : 0 < zProb p false) (hz1 : 0 < zProb p true) :
    pearlIVInequality p false ≤ 1 ∧ pearlIVInequality p true ≤ 1 := by
  rcases h with ⟨M, hIV, hp⟩
  rcases (inIVModelATE_iff_inIVBilinearATE (p := p) (δ := M.ate)).1 ⟨M, hIV, hp, rfl⟩ with
    ⟨α, hα, β, hβ, q, hα01, hα10, hq, hp', _⟩
  rcases iv_bilinear_Q hα hβ hα01 hα10 hq hp' hz0 hz1 with ⟨Q, hQnn, hQsum, hQcell⟩
  have hβsum : β (mkRespY false false) + β (mkRespY false true) +
      β (mkRespY true false) + β (mkRespY true true) = 1 := by
    have h := hβ.2
    rw [← Equiv.sum_comp respYEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool] at h
    simp_rw [Fintype.sum_bool] at h
    simp only [respYEquiv, Equiv.coe_fn_symm_mk] at h
    linarith
  have hcell_le : ∀ x y z : Bool,
      condXYGivenZ p x y z ≤ ∑ rY : RespY Bool Bool, if rY x = y then β rY else 0 := by
    intro x y z
    rw [← hQcell x y z]
    refine Finset.sum_le_sum fun rY _ => ?_
    split_ifs
    · have hsum := hQsum rY z
      have h0 := hQnn rY false z
      have h1 := hQnn rY true z
      cases x <;> linarith
    · exact le_rfl
  have hsum_y : ∀ x : Bool,
      (∑ rY : RespY Bool Bool, if rY x = false then β rY else 0) +
      (∑ rY : RespY Bool Bool, if rY x = true then β rY else 0) = 1 := by
    intro x
    rw [← Finset.sum_add_distrib]
    have : ∀ rY : RespY Bool Bool,
        (if rY x = false then β rY else 0) + (if rY x = true then β rY else 0) = β rY := by
      intro rY; cases rY x <;> simp
    simp_rw [this]
    exact hβ.2
  constructor
  · dsimp [pearlIVInequality]
    have h00 := hcell_le false false false
    have h01 := hcell_le false false true
    have h10 := hcell_le false true false
    have h11 := hcell_le false true true
    have htot := hsum_y false
    linarith [max_le h00 h01, max_le h10 h11]
  · dsimp [pearlIVInequality]
    have h00 := hcell_le true false false
    have h01 := hcell_le true false true
    have h10 := hcell_le true true false
    have h11 := hcell_le true true true
    have htot := hsum_y true
    linarith [max_le h00 h01, max_le h10 h11]

/-- **Validity of the Balke–Pearl (1997) bounds under the binary IV model.** Every average
treatment effect realized by a binary IV model with `0 < P(Z = 0)` and `0 < P(Z = 1)` lies
inside `[balkePearlLower p, balkePearlUpper p]`. -/
theorem inIVModelATE_implies_balkePearl {p : BinCubeDist} {δ : ℝ}
    (h : InIVModelATE p δ) (hz0 : 0 < zProb p false) (hz1 : 0 < zProb p true) :
    balkePearlLower p ≤ δ ∧ δ ≤ balkePearlUpper p := by
  rcases inIVModelATE_iff_inIVBilinearATE.1 h with
    ⟨α, hα, β, hβ, q, hα01, hα10, hq, hp', rfl⟩
  rcases iv_bilinear_Q hα hβ hα01 hα10 hq hp' hz0 hz1 with ⟨Q, hQnn, hQsum, hQcell⟩
  -- Unpack the four response types r00, r01, r10, r11 and all 16 Q values.
  let r00 := mkRespY false false
  let r01 := mkRespY false true
  let r10 := mkRespY true false
  let r11 := mkRespY true true
  have hβ_sum : β r00 + β r01 + β r10 + β r11 = 1 := by
    have ht := hβ.2
    rw [← Equiv.sum_comp respYEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool] at ht
    simp_rw [Fintype.sum_bool] at ht
    simp only [respYEquiv, Equiv.coe_fn_symm_mk] at ht
    dsimp [r00, r01, r10, r11]
    linarith
  have hATE : ateOf β = β r01 - β r10 := by
    dsimp [ateOf, r01, r10]
    simp_rw [← Equiv.sum_comp respYEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [respYEquiv, Equiv.coe_fn_symm_mk, mkRespY_false, mkRespY_true]
    norm_num
  have hcell_eq : ∀ x y z : Bool,
      condXYGivenZ p x y z =
        (if r00 x = y then Q r00 x z else 0) +
        (if r01 x = y then Q r01 x z else 0) +
        (if r10 x = y then Q r10 x z else 0) +
        (if r11 x = y then Q r11 x z else 0) := by
    intro x y z
    rw [← hQcell x y z, ← Equiv.sum_comp respYEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    simp_rw [Fintype.sum_bool]
    simp only [respYEquiv, Equiv.coe_fn_symm_mk]
    dsimp [r00, r01, r10, r11]
    ring
  have hc000 : condXYGivenZ p false false false = Q r00 false false + Q r01 false false := by
    rw [hcell_eq]; simp [r00, r01, r10, r11]
  have hc001 : condXYGivenZ p false false true = Q r00 false true + Q r01 false true := by
    rw [hcell_eq]; simp [r00, r01, r10, r11]
  have hc010 : condXYGivenZ p false true false = Q r10 false false + Q r11 false false := by
    rw [hcell_eq]; simp [r00, r01, r10, r11]
  have hc011 : condXYGivenZ p false true true = Q r10 false true + Q r11 false true := by
    rw [hcell_eq]; simp [r00, r01, r10, r11]
  have hc100 : condXYGivenZ p true false false = Q r00 true false + Q r10 true false := by
    rw [hcell_eq]; simp [r00, r01, r10, r11]
  have hc101 : condXYGivenZ p true false true = Q r00 true true + Q r10 true true := by
    rw [hcell_eq]; simp [r00, r01, r10, r11]
  have hc110 : condXYGivenZ p true true false = Q r01 true false + Q r11 true false := by
    rw [hcell_eq]; simp [r00, r01, r10, r11]
  have hc111 : condXYGivenZ p true true true = Q r01 true true + Q r11 true true := by
    rw [hcell_eq]; simp [r00, r01, r10, r11]
  have hs00_0 := hQsum r00 false; have hs00_1 := hQsum r00 true
  have hs01_0 := hQsum r01 false; have hs01_1 := hQsum r01 true
  have hs10_0 := hQsum r10 false; have hs10_1 := hQsum r10 true
  have hs11_0 := hQsum r11 false; have hs11_1 := hQsum r11 true
  have hq0000 := hQnn r00 false false; have hq0010 := hQnn r00 true false
  have hq0001 := hQnn r00 false true;  have hq0011 := hQnn r00 true true
  have hq0100 := hQnn r01 false false; have hq0110 := hQnn r01 true false
  have hq0101 := hQnn r01 false true;  have hq0111 := hQnn r01 true true
  have hq1000 := hQnn r10 false false; have hq1010 := hQnn r10 true false
  have hq1001 := hQnn r10 false true;  have hq1011 := hQnn r10 true true
  have hq1100 := hQnn r11 false false; have hq1110 := hQnn r11 true false
  have hq1101 := hQnn r11 false true;  have hq1111 := hQnn r11 true true
  rw [hATE]
  constructor
  · dsimp [balkePearlLower]
    refine max_le (max_le (max_le ?_ ?_) (max_le ?_ ?_)) (max_le (max_le ?_ ?_) (max_le ?_ ?_)) <;>
      linarith
  · dsimp [balkePearlUpper]
    refine le_min (le_min (le_min ?_ ?_) (le_min ?_ ?_)) (le_min (le_min ?_ ?_) (le_min ?_ ?_)) <;>
      linarith

/-! ## Strictness of the nesting `IV ⊂ UC ⊂ Manski` -/

/-- A UC distribution not in the binary IV model: puts `1/4` on each of `(0,0,0)`,
`(0,1,0)`, `(1,0,0)` and `(1,1,1)`. In the R package's cell order this is
`(1, 1, 1, 0, 0, 0, 0, 1) / 4`. -/
noncomputable def pUCNotIV : BinCubeDist
  | (false, false, false) => 1 / 4
  | (false, true, false) => 1 / 4
  | (true, false, false) => 1 / 4
  | (true, true, true) => 1 / 4
  | _ => 0

/-- `pUCNotIV` is realized by a UC model: `Z(0) = 0`, `Z(1) ~ Bern(1/2)`,
`Y(0) = Y(1) ~ Bern(1/2)` independent of `Z(1)`, and `X = 1{Z(1) = Y(1)}`. -/
theorem inUCModel_pUCNotIV : InUCModel pUCNotIV := by
  rw [inUCModel_iff_inUCBilinear]
  let α := alphaOf 1 (1 / 2) (1 / 2)
  let β := betaOf (1 / 2) (1 / 2) (1 / 2)
  let q : RespZ Bool Bool × RespY Bool Bool → Bool → ℝ := fun ⟨rZ, rY⟩ x =>
    if rZ true = rY true then (if x = true then 1 else 0) else (if x = false then 1 else 0)
  have hα : α ∈ stdSimplex ℝ (RespZ Bool Bool) := (alphaOf_mem_iff _ _ _).2 (by norm_num)
  have hβ : β ∈ stdSimplex ℝ (RespY Bool Bool) := (betaOf_mem_iff _ _ _).2 (by norm_num)
  have hq : ∀ r, q r ∈ stdSimplex ℝ Bool := by
    rintro ⟨rZ, rY⟩
    refine ⟨fun x => ?_, ?_⟩
    · dsimp [q]; split_ifs <;> norm_num
    · rw [Fintype.sum_bool]; dsimp [q]; split_ifs <;> norm_num
  refine ⟨α, hα, β, hβ, q, hq, funext fun ⟨x, y, z⟩ => ?_⟩
  dsimp [ucForward]
  rw [← Equiv.sum_comp respZEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool]
  simp_rw [Fintype.sum_bool, ← Equiv.sum_comp respYEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [respZEquiv, respYEquiv, Equiv.coe_fn_symm_mk]
  dsimp [α, β]
  simp only [alphaOf_mk, betaOf_mk]
  cases x <;> cases y <;> cases z <;> simp [q, mkRespZ, mkRespY, pUCNotIV] <;> norm_num

/-- `pUCNotIV` is not in the binary IV model: its Pearl instrumental inequality at `X = 1`
equals `4/3 > 1`. -/
theorem not_inIVModel_pUCNotIV : ¬ InIVModel pUCNotIV := by
  intro hIV
  have hz0 : 0 < zProb pUCNotIV false := by norm_num [zProb, pUCNotIV]
  have hz1 : 0 < zProb pUCNotIV true := by norm_num [zProb, pUCNotIV]
  have hpearl := (inIVModel_implies_pearlIV hIV hz0 hz1).2
  have hval : pearlIVInequality pUCNotIV true = 4 / 3 := by
    norm_num [pearlIVInequality, condXYGivenZ, zProb, pUCNotIV]
  linarith

/-- A distribution in the merged model that is not UC: puts `1/2` on `(0,0,0)` and
`(0,1,1)`. In the R package's cell order this is `(1, 0, 0, 0, 0, 0, 1, 0) / 2`. -/
noncomputable def pNotUC : BinCubeDist
  | (false, false, false) => 1 / 2
  | (false, true, true) => 1 / 2
  | _ => 0

/-- `pNotUC` belongs to the merged marginal model. -/
theorem inMergedModel_pNotUC : InMergedModel pNotUC := by
  rw [inMergedModel_iff_mem_stdSimplex]
  refine ⟨fun ⟨x, y, z⟩ => ?_, ?_⟩
  · cases x <;> cases y <;> cases z <;> norm_num [pNotUC]
  · rw [sum_binCubeDist]; norm_num [pNotUC]

/-- `pNotUC` is not UC: it violates Evans's single-cell bounds on arm `X = 0`. -/
theorem not_inUCModel_pNotUC : ¬ InUCModel pNotUC := by
  intro hUC
  have hp : pNotUC ∈ stdSimplex ℝ (Bool × Bool × Bool) :=
    (inMergedModel_iff_mem_stdSimplex pNotUC).1 inMergedModel_pNotUC
  have hev := (evansTheorem42_iff_evansSingleCell hp).1 (inUCModel_implies_evansTheorem42 hp hUC)
  rcases hev false with ⟨a₀, ⟨ha₀0, ha₀1⟩, b₀, ⟨hb₀0, hb₀1⟩, h000, _, _, h011⟩
  norm_num [pNotUC] at h000 h011
  have hprod : (1 / 2 : ℝ) * (1 / 2) ≤ a₀ * b₀ * ((1 - a₀) * (1 - b₀)) := by
    nlinarith
  have ham1 : a₀ * (1 - a₀) ≤ 1 / 4 := by nlinarith [sq_nonneg (a₀ - 1 / 2)]
  have ham2 : b₀ * (1 - b₀) ≤ 1 / 4 := by nlinarith [sq_nonneg (b₀ - 1 / 2)]
  have hmul : a₀ * b₀ * ((1 - a₀) * (1 - b₀)) ≤ 1 / 16 := by
    have h1 : 0 ≤ a₀ * (1 - a₀) := mul_nonneg ha₀0 (by linarith)
    have h2 : 0 ≤ b₀ * (1 - b₀) := mul_nonneg hb₀0 (by linarith)
    calc a₀ * b₀ * ((1 - a₀) * (1 - b₀))
        = (a₀ * (1 - a₀)) * (b₀ * (1 - b₀)) := by ring
      _ ≤ (1 / 4) * (1 / 4) := mul_le_mul ham1 ham2 h2 (by norm_num)
      _ = 1 / 16 := by norm_num
  linarith

/-- **UC is strictly tighter than Manski's bounds for the effect.** On `p4545`, Manski's
interval is `[-9/10, 1/10]` (so `δ = -1/2` is compatible with the merged model), whereas
UC restricts the effect to `{-4/5, 0}` and excludes `-1/2`. -/
theorem uc_ate_strictly_tighter_than_manski :
    InUCModel p4545 ∧ InMergedModelATE p4545 (-1 / 2) ∧ ¬ InUCModelATE p4545 (-1 / 2) := by
  have hp4545 : p4545 ∈ stdSimplex ℝ (Bool × Bool × Bool) := by
    refine ⟨fun ⟨x, y, z⟩ => ?_, ?_⟩
    · cases x <;> cases y <;> cases z <;> norm_num [p4545]
    · rw [sum_binCubeDist]; norm_num [p4545]
  refine ⟨uc_ate_strictly_tighter_than_evans.1, ?_, ?_⟩
  · rw [inMergedModelATE_iff_manskiBounds hp4545]
    norm_num [manskiLower, manskiUpper, p4545]
  · intro h
    rcases (p4545_ate_iff (-1 / 2)).1 h with h1 | h1 <;> norm_num at h1

/-! ## Balke–Pearl is not valid under UC (`pStar`) -/

/-- The counterexample distribution `pStar`: `100 p*(x, y, z)` takes the values
`000: 36, 001: 4, 010: 9, 011: 1, 100: 1, 101: 9, 110: 4, 111: 36`.
In the R package's cell order this is `(36, 1, 9, 4, 4, 9, 1, 36) / 100`. -/
noncomputable def pStar : BinCubeDist
  | (false, false, false) => 36 / 100
  | (false, false, true)  => 4 / 100
  | (false, true, false)  => 9 / 100
  | (false, true, true)   => 1 / 100
  | (true, false, false)  => 1 / 100
  | (true, false, true)   => 9 / 100
  | (true, true, false)   => 4 / 100
  | (true, true, true)    => 36 / 100

/-- `pStar` has strictly positive probability on all eight cells. -/
theorem pStar_pos (c : Bool × Bool × Bool) : 0 < pStar c := by
  rcases c with ⟨x, y, z⟩
  cases x <;> cases y <;> cases z <;> norm_num [pStar]

/-- `pStar` is a probability distribution on the binary cube. -/
theorem pStar_mem_stdSimplex : pStar ∈ stdSimplex ℝ (Bool × Bool × Bool) := by
  refine ⟨fun c => (pStar_pos c).le, ?_⟩
  rw [sum_binCubeDist]
  norm_num [pStar]

/-- Both of Pearl's instrumental inequalities equal `9/10 < 1` at `pStar`. -/
theorem pStar_pearlIV_eq :
    pearlIVInequality pStar false = 9 / 10 ∧ pearlIVInequality pStar true = 9 / 10 := by
  constructor <;> norm_num [pearlIVInequality, condXYGivenZ, zProb, pStar]

/-- At `pStar`, the Balke–Pearl interval is `[11/25, 16/25]`. -/
theorem pStar_balkePearl_eq :
    balkePearlLower pStar = 11 / 25 ∧ balkePearlUpper pStar = 16 / 25 := by
  constructor <;> norm_num [balkePearlLower, balkePearlUpper, condXYGivenZ, zProb, pStar]

/-- At `pStar`, Manski's no-assumption interval is `[-1/5, 4/5]`. -/
theorem pStar_manski_eq :
    manskiLower pStar = -1 / 5 ∧ manskiUpper pStar = 4 / 5 := by
  constructor <;> norm_num [manskiLower, manskiUpper, pStar]

/-- Helper: convex combinations of two realizations sharing the same `α` remain realizations
with the same `α`, interpolating their average treatment effects linearly. -/
private lemma convex_comb_fixed_alpha {p : BinCubeDist} {α : RespZ Bool Bool → ℝ}
    {β₁ β₂ : RespY Bool Bool → ℝ}
    {q₁ q₂ : RespZ Bool Bool × RespY Bool Bool → Bool → ℝ}
    (hβ₁ : β₁ ∈ stdSimplex ℝ (RespY Bool Bool))
    (hβ₂ : β₂ ∈ stdSimplex ℝ (RespY Bool Bool))
    (hq₁ : ∀ r, q₁ r ∈ stdSimplex ℝ Bool)
    (hq₂ : ∀ r, q₂ r ∈ stdSimplex ℝ Bool)
    (hp₁ : p = ucForward α β₁ q₁) (hp₂ : p = ucForward α β₂ q₂)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    ∃ β ∈ stdSimplex ℝ (RespY Bool Bool),
    ∃ q : RespZ Bool Bool × RespY Bool Bool → Bool → ℝ,
      (∀ r, q r ∈ stdSimplex ℝ Bool) ∧
      p = ucForward α β q ∧
      ateOf β = (1 - lam) * ateOf β₁ + lam * ateOf β₂ := by
  let β : RespY Bool Bool → ℝ := fun rY => (1 - lam) * β₁ rY + lam * β₂ rY
  let q : RespZ Bool Bool × RespY Bool Bool → Bool → ℝ := fun ⟨rZ, rY⟩ x =>
    if h : β rY = 0 then (if x = false then 1 else 0)
    else ((1 - lam) * β₁ rY * q₁ (rZ, rY) x + lam * β₂ rY * q₂ (rZ, rY) x) / β rY
  have hβ : β ∈ stdSimplex ℝ (RespY Bool Bool) := by
    refine ⟨fun rY => add_nonneg (mul_nonneg (by linarith) (hβ₁.1 rY))
      (mul_nonneg hlam0 (hβ₂.1 rY)), ?_⟩
    dsimp [β]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hβ₁.2, hβ₂.2]
    ring
  have hq : ∀ r, q r ∈ stdSimplex ℝ Bool := by
    rintro ⟨rZ, rY⟩
    by_cases h0 : β rY = 0
    · refine ⟨fun x => ?_, ?_⟩
      · dsimp [q]; rw [if_pos h0]; split_ifs <;> norm_num
      · rw [Fintype.sum_bool]; dsimp [q]; simp [h0]
    · have hpos : 0 < β rY := lt_of_le_of_ne (hβ.1 rY) (Ne.symm h0)
      refine ⟨fun x => ?_, ?_⟩
      · dsimp [q]; rw [if_neg h0]
        refine div_nonneg (add_nonneg ?_ ?_) hpos.le
        · exact mul_nonneg (mul_nonneg (by linarith) (hβ₁.1 rY)) ((hq₁ _).1 x)
        · exact mul_nonneg (mul_nonneg hlam0 (hβ₂.1 rY)) ((hq₂ _).1 x)
      · rw [Fintype.sum_bool]
        dsimp [q]; simp_rw [if_neg h0]
        have hs1 := (hq₁ (rZ, rY)).2; rw [Fintype.sum_bool] at hs1
        have hs2 := (hq₂ (rZ, rY)).2; rw [Fintype.sum_bool] at hs2
        rw [← add_div]
        have hnum :
            ((1 - lam) * β₁ rY * q₁ (rZ, rY) true + lam * β₂ rY * q₂ (rZ, rY) true) +
            ((1 - lam) * β₁ rY * q₁ (rZ, rY) false + lam * β₂ rY * q₂ (rZ, rY) false) = β rY := by
          dsimp [β]
          calc ((1 - lam) * β₁ rY * q₁ (rZ, rY) true + lam * β₂ rY * q₂ (rZ, rY) true) +
               ((1 - lam) * β₁ rY * q₁ (rZ, rY) false + lam * β₂ rY * q₂ (rZ, rY) false)
              = (1 - lam) * β₁ rY * (q₁ (rZ, rY) true + q₁ (rZ, rY) false) +
                lam * β₂ rY * (q₂ (rZ, rY) true + q₂ (rZ, rY) false) := by ring
            _ = (1 - lam) * β₁ rY * 1 + lam * β₂ rY * 1 := by rw [hs1, hs2]
            _ = (1 - lam) * β₁ rY + lam * β₂ rY := by ring
        rw [hnum, div_self h0]
  have hprod : ∀ rZ rY x,
      β rY * q (rZ, rY) x = (1 - lam) * β₁ rY * q₁ (rZ, rY) x + lam * β₂ rY * q₂ (rZ, rY) x := by
    intro rZ rY x
    by_cases h0 : β rY = 0
    · have h1 : (1 - lam) * β₁ rY = 0 := by
        have ha : 0 ≤ (1 - lam) * β₁ rY := mul_nonneg (by linarith) (hβ₁.1 rY)
        have hb : 0 ≤ lam * β₂ rY := mul_nonneg hlam0 (hβ₂.1 rY)
        dsimp [β] at h0; linarith
      have h2 : lam * β₂ rY = 0 := by
        have ha : 0 ≤ (1 - lam) * β₁ rY := mul_nonneg (by linarith) (hβ₁.1 rY)
        have hb : 0 ≤ lam * β₂ rY := mul_nonneg hlam0 (hβ₂.1 rY)
        dsimp [β] at h0; linarith
      rw [h0, zero_mul, h1, h2]; ring
    · dsimp [q]; rw [if_neg h0, mul_div_cancel₀ _ h0]
  have hp : p = ucForward α β q := by
    funext xyz
    have h1 := congrFun hp₁ xyz
    have h2 := congrFun hp₂ xyz
    have hcomb : p xyz = (1 - lam) * ucForward α β₁ q₁ xyz + lam * ucForward α β₂ q₂ xyz := by
      rw [← h1, ← h2]; ring
    rw [hcomb]
    dsimp [ucForward]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun rZ _ => Finset.sum_congr rfl fun rY _ => ?_
    split_ifs
    · have hEq := hprod rZ rY xyz.1
      calc (1 - lam) * (α rZ * β₁ rY * q₁ (rZ, rY) xyz.1) +
           lam * (α rZ * β₂ rY * q₂ (rZ, rY) xyz.1)
          = α rZ * ((1 - lam) * β₁ rY * q₁ (rZ, rY) xyz.1 +
                    lam * β₂ rY * q₂ (rZ, rY) xyz.1) := by ring
        _ = α rZ * (β rY * q (rZ, rY) xyz.1) := by rw [← hEq]
        _ = α rZ * β rY * q (rZ, rY) xyz.1 := by ring
    · ring
  have hate : ateOf β = (1 - lam) * ateOf β₁ + lam * ateOf β₂ := by
    dsimp [ateOf, β]
    have hstep : ∀ x : Bool,
        (∑ rY : RespY Bool Bool, if rY x = true then (1 - lam) * β₁ rY + lam * β₂ rY else 0) =
        (1 - lam) * (∑ rY : RespY Bool Bool, if rY x = true then β₁ rY else 0) +
        lam * (∑ rY : RespY Bool Bool, if rY x = true then β₂ rY else 0) := by
      intro x
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun rY _ => by split_ifs <;> ring
    rw [hstep true, hstep false]; ring
  exact ⟨β, hβ, q, hq, hp, hate⟩

/-- **The binary IV identified set at `pStar` is `[11/25, 16/25]`.** In particular `pStar`
lies in the binary IV marginal model, and the Balke–Pearl bounds at `pStar` are attained
by IV models. -/
theorem pStar_inIVModelATE_iff (δ : ℝ) :
    InIVModelATE pStar δ ↔ 11 / 25 ≤ δ ∧ δ ≤ 16 / 25 := by
  constructor
  · intro h
    have hz0 : 0 < zProb pStar false := by norm_num [zProb, pStar]
    have hz1 : 0 < zProb pStar true := by norm_num [zProb, pStar]
    have hbp := inIVModelATE_implies_balkePearl h hz0 hz1
    rw [pStar_balkePearl_eq.1, pStar_balkePearl_eq.2] at hbp
    exact hbp
  · rintro ⟨hlo, hhi⟩
    rw [inIVModelATE_iff_inIVBilinearATE]
    -- Shared constant-Z distribution α: P(Z ≡ 0) = 1/2, P(Z ≡ 1) = 1/2.
    let α := alphaOf (1 / 2) (1 / 2) (1 / 2)
    have hα : α ∈ stdSimplex ℝ (RespZ Bool Bool) := (alphaOf_mem_iff _ _ _).2 (by norm_num)
    have hα01 : α (mkRespZ false true) = 0 := by simp [α, alphaOf_mk]
    have hα10 : α (mkRespZ true false) = 0 := by simp [α, alphaOf_mk]
    -- Lower-endpoint IV witness attaining δ = 11/25:
    -- β₁ = (2/25, 16/25, 1/5, 2/25) on (00, 01, 10, 11), so b₀ = 18/25, b₁ = 7/25, t = 2/25.
    let β₁ := betaOf (18 / 25) (7 / 25) (2 / 25)
    have hβ₁ : β₁ ∈ stdSimplex ℝ (RespY Bool Bool) := (betaOf_mem_iff _ _ _).2 (by norm_num)
    let q₁ : RespZ Bool Bool × RespY Bool Bool → Bool → ℝ := fun ⟨rZ, rY⟩ x =>
      let p0 : ℝ := match rZ false, rY false, rY true with
        | false, false, false => 1
        | false, true,  false => 9 / 10
        | false, false, true  => 1
        | false, true,  true  => 0
        | true,  false, false => 1
        | true,  true,  false => 1 / 10
        | true,  false, true  => 0
        | true,  true,  true  => 0
      if x = false then p0 else 1 - p0
    have hq₁ : ∀ r, q₁ r ∈ stdSimplex ℝ Bool := by
      rintro ⟨rZ, rY⟩
      refine ⟨fun x => ?_, ?_⟩
      · dsimp [q₁]; cases rZ false <;> cases rY false <;> cases rY true <;> cases x <;> norm_num
      · rw [Fintype.sum_bool]; dsimp [q₁]
        cases rZ false <;> cases rY false <;> cases rY true <;> norm_num
    have hp₁ : pStar = ucForward α β₁ q₁ := by
      funext ⟨x, y, z⟩
      dsimp [ucForward]
      rw [← Equiv.sum_comp respZEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool]
      simp_rw [Fintype.sum_bool, ← Equiv.sum_comp respYEquiv.symm, Fintype.sum_prod_type,
        Fintype.sum_bool]
      simp only [respZEquiv, respYEquiv, Equiv.coe_fn_symm_mk]
      dsimp [α, β₁]
      simp only [alphaOf_mk, betaOf_mk]
      cases x <;> cases y <;> cases z <;> simp [q₁, mkRespZ, mkRespY, pStar] <;> norm_num
    have hate₁ : ateOf β₁ = 11 / 25 := by rw [ateOf_betaOf]; norm_num
    -- Upper-endpoint IV witness attaining δ = 16/25:
    -- β₂ = (1/50, 4/5, 4/25, 1/50) on (00, 01, 10, 11), so b₀ = 41/50, b₁ = 9/50, t = 1/50.
    let β₂ := betaOf (41 / 50) (9 / 50) (1 / 50)
    have hβ₂ : β₂ ∈ stdSimplex ℝ (RespY Bool Bool) := (betaOf_mem_iff _ _ _).2 (by norm_num)
    let q₂ : RespZ Bool Bool × RespY Bool Bool → Bool → ℝ := fun ⟨rZ, rY⟩ x =>
      let p0 : ℝ := match rZ false, rY false, rY true with
        | false, false, false => 0
        | false, true,  false => 1
        | false, false, true  => 9 / 10
        | false, true,  true  => 1
        | true,  false, false => 0
        | true,  true,  false => 0
        | true,  false, true  => 1 / 10
        | true,  true,  true  => 1
      if x = false then p0 else 1 - p0
    have hq₂ : ∀ r, q₂ r ∈ stdSimplex ℝ Bool := by
      rintro ⟨rZ, rY⟩
      refine ⟨fun x => ?_, ?_⟩
      · dsimp [q₂]; cases rZ false <;> cases rY false <;> cases rY true <;> cases x <;> norm_num
      · rw [Fintype.sum_bool]; dsimp [q₂]
        cases rZ false <;> cases rY false <;> cases rY true <;> norm_num
    have hp₂ : pStar = ucForward α β₂ q₂ := by
      funext ⟨x, y, z⟩
      dsimp [ucForward]
      rw [← Equiv.sum_comp respZEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool]
      simp_rw [Fintype.sum_bool, ← Equiv.sum_comp respYEquiv.symm, Fintype.sum_prod_type,
        Fintype.sum_bool]
      simp only [respZEquiv, respYEquiv, Equiv.coe_fn_symm_mk]
      dsimp [α, β₂]
      simp only [alphaOf_mk, betaOf_mk]
      cases x <;> cases y <;> cases z <;> simp [q₂, mkRespZ, mkRespY, pStar] <;> norm_num
    have hate₂ : ateOf β₂ = 16 / 25 := by rw [ateOf_betaOf]; norm_num
    let lam : ℝ := (δ - 11 / 25) / (5 / 25)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by norm_num)
    have hlam1 : lam ≤ 1 := (div_le_one (by norm_num)).2 (by linarith)
    rcases convex_comb_fixed_alpha hβ₁ hβ₂ hq₁ hq₂ hp₁ hp₂ hlam0 hlam1 with
      ⟨β, hβ, q, hq, hp, hate⟩
    refine ⟨α, hα, β, hβ, q, hα01, hα10, hq, hp, ?_⟩
    rw [hate, hate₁, hate₂]
    dsimp [lam]
    ring

/-- **The UC identified set at `pStar` is the entire Manski interval `[-1/5, 4/5]`.** In
particular `pStar` is realized by a UC model with true effect `δ = 0`. -/
theorem pStar_inUCModelATE_iff (δ : ℝ) :
    InUCModelATE pStar δ ↔ -1 / 5 ≤ δ ∧ δ ≤ 4 / 5 := by
  constructor
  · intro h
    have hm := inUCModelATE_implies_manskiBounds h
    rw [pStar_manski_eq.1, pStar_manski_eq.2] at hm
    exact hm
  · rintro ⟨hlo, hhi⟩
    rw [inUCModelATE_iff_inUCBilinearATE]
    -- Shared α: 1/10 on Z ≡ 0, 8/10 on Z(x) = x, 1/10 on Z ≡ 1 (a₀ = 9/10, a₁ = 1/10, s = 1/10).
    let α := alphaOf (9 / 10) (1 / 10) (1 / 10)
    have hα : α ∈ stdSimplex ℝ (RespZ Bool Bool) := (alphaOf_mem_iff _ _ _).2 (by norm_num)
    -- Lower-endpoint UC witness attaining δ = -1/5:
    -- β₁ = (2/5, 0, 1/5, 2/5) on (00, 01, 10, 11), so b₀ = 2/5, b₁ = 3/5, t = 2/5.
    let β₁ := betaOf (2 / 5) (3 / 5) (2 / 5)
    have hβ₁ : β₁ ∈ stdSimplex ℝ (RespY Bool Bool) := (betaOf_mem_iff _ _ _).2 (by norm_num)
    let q₁ : RespZ Bool Bool × RespY Bool Bool → Bool → ℝ := fun ⟨_, rY⟩ x =>
      let p0 : ℝ := match rY false, rY true with
        | false, false => 1
        | true,  false => 1 / 2
        | false, true  => 0
        | true,  true  => 0
      if x = false then p0 else 1 - p0
    have hq₁ : ∀ r, q₁ r ∈ stdSimplex ℝ Bool := by
      rintro ⟨_, rY⟩
      refine ⟨fun x => ?_, ?_⟩
      · dsimp [q₁]; cases rY false <;> cases rY true <;> cases x <;> norm_num
      · rw [Fintype.sum_bool]; dsimp [q₁]; cases rY false <;> cases rY true <;> norm_num
    have hp₁ : pStar = ucForward α β₁ q₁ := by
      funext ⟨x, y, z⟩
      dsimp [ucForward]
      rw [← Equiv.sum_comp respZEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool]
      simp_rw [Fintype.sum_bool, ← Equiv.sum_comp respYEquiv.symm, Fintype.sum_prod_type,
        Fintype.sum_bool]
      simp only [respZEquiv, respYEquiv, Equiv.coe_fn_symm_mk]
      dsimp [α, β₁]
      simp only [alphaOf_mk, betaOf_mk]
      cases x <;> cases y <;> cases z <;> simp [q₁, mkRespZ, mkRespY, pStar] <;> norm_num
    have hate₁ : ateOf β₁ = -1 / 5 := by rw [ateOf_betaOf]; norm_num
    -- Upper-endpoint UC witness attaining δ = 4/5:
    -- β₂ = (1/10, 4/5, 0, 1/10) on (00, 01, 10, 11), so b₀ = 9/10, b₁ = 1/10, t = 1/10.
    let β₂ := betaOf (9 / 10) (1 / 10) (1 / 10)
    have hβ₂ : β₂ ∈ stdSimplex ℝ (RespY Bool Bool) := (betaOf_mem_iff _ _ _).2 (by norm_num)
    let q₂ : RespZ Bool Bool × RespY Bool Bool → Bool → ℝ := fun ⟨_, rY⟩ x =>
      let p0 : ℝ := match rY false, rY true with
        | false, false => 0
        | true,  false => 0
        | false, true  => 1 / 2
        | true,  true  => 1
      if x = false then p0 else 1 - p0
    have hq₂ : ∀ r, q₂ r ∈ stdSimplex ℝ Bool := by
      rintro ⟨_, rY⟩
      refine ⟨fun x => ?_, ?_⟩
      · dsimp [q₂]; cases rY false <;> cases rY true <;> cases x <;> norm_num
      · rw [Fintype.sum_bool]; dsimp [q₂]; cases rY false <;> cases rY true <;> norm_num
    have hp₂ : pStar = ucForward α β₂ q₂ := by
      funext ⟨x, y, z⟩
      dsimp [ucForward]
      rw [← Equiv.sum_comp respZEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool]
      simp_rw [Fintype.sum_bool, ← Equiv.sum_comp respYEquiv.symm, Fintype.sum_prod_type,
        Fintype.sum_bool]
      simp only [respZEquiv, respYEquiv, Equiv.coe_fn_symm_mk]
      dsimp [α, β₂]
      simp only [alphaOf_mk, betaOf_mk]
      cases x <;> cases y <;> cases z <;> simp [q₂, mkRespZ, mkRespY, pStar] <;> norm_num
    have hate₂ : ateOf β₂ = 4 / 5 := by rw [ateOf_betaOf]; norm_num
    let lam : ℝ := δ + 1 / 5
    have hlam0 : 0 ≤ lam := by dsimp [lam]; linarith
    have hlam1 : lam ≤ 1 := by dsimp [lam]; linarith
    rcases convex_comb_fixed_alpha hβ₁ hβ₂ hq₁ hq₂ hp₁ hp₂ hlam0 hlam1 with
      ⟨β, hβ, q, hq, hp, hate⟩
    refine ⟨α, hα, β, hβ, q, hq, hp, ?_⟩
    rw [hate, hate₁, hate₂]
    dsimp [lam]
    ring

/-- **Balke–Pearl is invalid under UC, even on a full-support distribution interior to the
IV model.** The distribution `pStar` has strictly positive probability on all eight cells,
belongs to the binary IV marginal model with strict slack in both of Pearl's instrumental
inequalities (`9/10 < 1`), and is realized by a UC model with true effect `0`, yet the
Balke–Pearl lower bound `11/25` strictly exceeds `0` and no binary IV model realizing
`pStar` has effect `0`. -/
theorem balkePearl_invalid_under_UC :
    (∀ c, 0 < pStar c) ∧
    InIVModel pStar ∧
    pearlIVInequality pStar false < 1 ∧
    pearlIVInequality pStar true < 1 ∧
    InUCModelATE pStar 0 ∧
    ¬ InIVModelATE pStar 0 ∧
    0 < balkePearlLower pStar := by
  refine ⟨pStar_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases (pStar_inIVModelATE_iff (11 / 25)).2 (by norm_num) with ⟨M, hIV, hp, _⟩
    exact ⟨M, hIV, hp⟩
  · rw [pStar_pearlIV_eq.1]; norm_num
  · rw [pStar_pearlIV_eq.2]; norm_num
  · exact (pStar_inUCModelATE_iff 0).2 (by norm_num)
  · intro h
    have := (pStar_inIVModelATE_iff 0).1 h
    norm_num at this
  · rw [pStar_balkePearl_eq.1]; norm_num

end ManskiIVComparison

end UCConstraints
