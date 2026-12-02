/-
Copyright (c) 2026 Michael C. Sachs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UCConstraints.BinaryCubeAlgebraic

/-!
# A closed-form witness: the inequality of Sihag, Patra and Pan

S. Sihag, P. Patra and A. K. Pan, *Full characterization of classicality in minimal
no-input causal network: a noise-robust witness*, arXiv:2612.00261, prove a necessary
condition for a distribution on the binary cube to be UC that is a single closed-form
inequality, unlike the cut inequalities of the earlier chapters, which are quantified over
the two response-type distributions. This chapter formalizes their Theorem 1.

The variables of the paper are ours under the relabeling Bob = `X`, Alice = `Z`,
Charlie = `Y`, with their `b₊`, `a₊` and `c₊` the values `false` of `X`, `Z` and `Y`. With

`p₁ = p(0,0,0)`, `p₂ = p(0,1,0)`, `p₃ = p(0,0,1)`, `p₄ = p(0,1,1)`,
`p₅ = p(1,0,0)`, `p₆ = p(1,1,0)`, `p₇ = p(1,0,1)`, `p₈ = p(1,1,1)`,

their quantities (their equation (7)) are

`R = 1 − p₅ − p₈`, `D = √(R² − 4 p₅ p₈)`, `M = max p₁ p₄`, `m = min p₁ p₄`,
`G = p₂ + p₃ + p₆`, and `W = 2M (R + D − 2p₇ − 2m) + G²`.

`W ≥ 0` is necessary; it is not sufficient, since it is a single inequality. The paper's
Lemma 1, that `4 p₅ p₈ ≤ R²` whenever `p` is UC, is what makes `D` real, and it follows from
Evans's single-cell bound in one arm: `p₅ ≤ P(Z(1)=0) P(Y(1)=0)` and
`p₈ ≤ P(Z(1)=1) P(Y(1)=1)` give `√p₅ + √p₈ ≤ 1` by Cauchy–Schwarz, and that is
`4 p₅ p₈ ≤ (1 − p₅ − p₈)²`.

For Theorem 1 the paper indexes the hidden variables by an explicit list of 60 deterministic
strategies of the central party, and proves its Lemma 2 for four auxiliary block masses
`x₁, x₂, x₃, x₄`. In the bilinear form `p = ucForward α β q` the same objects are simpler to
name. Write `a₁ = P(Z(1) = 0)`, `b₁ = P(Y(1) = 0)` and `X = a₁ (1 − b₁)`. The four piles with
`Z(1) = 0` and `Y(1) = 1` have total mass `X`; each pours its `X = 0` part into the cell with
its own labels, that is into `p₁`, `p₂`, `p₃` and `p₄` (the paper's Lemma 2(a)), and its
`X = 1` part into `p₆`, which is the identity `X = x₁ + x₂ + x₃ + x₄ + p₆` of Lemma 2(c).
Cauchy–Schwarz applied to the `p₁` and `p₄` parts, whose pile masses are `α(00) β(01)` and
`α(10) β(11)`, bounds the two parts by `X` (Lemma 2(f)). What remains is the real arithmetic
of the paper's chain (B26)–(B32), isolated here as `spp_core`.

## Results

1. `uc_spp_disc_nonneg`: the discriminant is nonnegative (the paper's Lemma 1).
2. `uc_spp_witness_nonneg`: `0 ≤ W` for every UC distribution (the paper's Theorem 1).
3. `sppW_pointMass`: the bound is attained, at the distribution with `p₇ = 1`.
-/

namespace UCConstraints

section BinaryCubeWitness

/-!
## The witness

The five quantities and `W` are functions of the eight cells alone; they do not mention
`α`, `β` or `q`.
-/

/-- `R = 1 - p(1,0,0) - p(1,1,1)`, the mass of `p` outside the two `X = 1` cells with
`y = z`. -/
noncomputable def sppR (p : BinCubeDist) : ℝ :=
  1 - p (true, false, false) - p (true, true, true)

/-- `D = √(R² - 4 p(1,0,0) p(1,1,1))`, real by `uc_spp_disc_nonneg`. -/
noncomputable def sppD (p : BinCubeDist) : ℝ :=
  Real.sqrt (sppR p ^ 2 - 4 * p (true, false, false) * p (true, true, true))

/-- `M = max p(0,0,0) p(0,1,1)`, the larger of the two `X = 0` cells with `y = z`. -/
noncomputable def sppMax (p : BinCubeDist) : ℝ :=
  max (p (false, false, false)) (p (false, true, true))

/-- `m = min p(0,0,0) p(0,1,1)`, the smaller of the two `X = 0` cells with `y = z`. -/
noncomputable def sppMin (p : BinCubeDist) : ℝ :=
  min (p (false, false, false)) (p (false, true, true))

/-- `G = p(0,1,0) + p(0,0,1) + p(1,1,0)`, the mass of the three cells with `y ≠ z` other
than `p(1,0,1)`. -/
noncomputable def sppG (p : BinCubeDist) : ℝ :=
  p (false, true, false) + p (false, false, true) + p (true, true, false)

/-- The Sihag–Patra–Pan witness `W = 2M (R + D - 2p₇ - 2m) + G²` of their equation (7). -/
noncomputable def sppW (p : BinCubeDist) : ℝ :=
  2 * sppMax p * (sppR p + sppD p - 2 * p (true, false, true) - 2 * sppMin p) + sppG p ^ 2

/-- The arithmetic mean–geometric mean inequality, the form used below. -/
private lemma two_mul_sqrt_mul_le_add {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    2 * Real.sqrt (u * v) ≤ u + v := by
  rw [Real.sqrt_mul hu v]
  nlinarith [two_mul_le_add_sq (Real.sqrt u) (Real.sqrt v), Real.sq_sqrt hu, Real.sq_sqrt hv]

/-- Cauchy–Schwarz for two products of nonnegative reals. -/
private lemma sqrt_mul_add_sqrt_mul_le_sqrt_mul {u v u' v' : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : 0 ≤ u') (hv' : 0 ≤ v') :
    Real.sqrt (u * v) + Real.sqrt (u' * v') ≤ Real.sqrt ((u + u') * (v + v')) := by
  have hL : 0 ≤ Real.sqrt (u * v) + Real.sqrt (u' * v') := by positivity
  have hR : 0 ≤ Real.sqrt ((u + u') * (v + v')) := Real.sqrt_nonneg _
  have hamgm : 2 * Real.sqrt ((u * v) * (u' * v')) ≤ u * v' + u' * v := by
    rw [show (u * v) * (u' * v') = (u * v') * (u' * v) by ring]
    rw [Real.sqrt_mul (mul_nonneg hu hv') (u' * v)]
    nlinarith [two_mul_le_add_sq (Real.sqrt (u * v')) (Real.sqrt (u' * v)),
      Real.sq_sqrt (mul_nonneg hu hv'), Real.sq_sqrt (mul_nonneg hu' hv)]
  have hsq : (Real.sqrt (u * v) + Real.sqrt (u' * v')) ^ 2 ≤ (u + u') * (v + v') := by
    rw [add_sq, Real.sq_sqrt (mul_nonneg hu hv), Real.sq_sqrt (mul_nonneg hu' hv')]
    nlinarith [hamgm, Real.sqrt_mul (mul_nonneg hu hv) (u' * v')]
  have hsq' : (Real.sqrt (u * v) + Real.sqrt (u' * v')) ^ 2 ≤
      (Real.sqrt ((u + u') * (v + v'))) ^ 2 := by
    rw [Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))]
    exact hsq
  have h := sq_le_sq.mp hsq'
  rwa [abs_of_nonneg hL, abs_of_nonneg hR] at h

/-- Cauchy–Schwarz in the form that Lemma 1 uses: for `a`, `b` in `[0, 1]`,
`√a √b + √(1-a) √(1-b) ≤ 1`. -/
private lemma sqrt_mul_add_sqrt_mul_le_one {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt a * Real.sqrt b + Real.sqrt (1 - a) * Real.sqrt (1 - b) ≤ 1 := by
  have ha0 : 0 ≤ a := ha.1
  have hb0 : 0 ≤ b := hb.1
  have h1a : 0 ≤ 1 - a := by linarith [ha.2]
  have h1b : 0 ≤ 1 - b := by linarith [hb.2]
  have hL : 0 ≤ Real.sqrt a * Real.sqrt b + Real.sqrt (1 - a) * Real.sqrt (1 - b) := by
    positivity
  have hsq : (Real.sqrt a * Real.sqrt b + Real.sqrt (1 - a) * Real.sqrt (1 - b)) ^ 2 ≤
      (1 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt a * Real.sqrt (1 - b) - Real.sqrt (1 - a) * Real.sqrt b),
      Real.sq_sqrt ha0, Real.sq_sqrt hb0, Real.sq_sqrt h1a, Real.sq_sqrt h1b]
  have h := sq_le_sq.mp hsq
  rwa [abs_of_nonneg hL, abs_one] at h

/-- **SPP Lemma 1.** Every UC distribution satisfies `4 p(1,0,0) p(1,1,1) ≤ R²`, so the
discriminant `R² - 4 p(1,0,0) p(1,1,1)` of the witness is nonnegative. -/
theorem uc_spp_disc_nonneg {p : BinCubeDist}
    (hp : p ∈ stdSimplex ℝ (Bool × Bool × Bool)) (huc : InUCModel p) :
    4 * p (true, false, false) * p (true, true, true) ≤ sppR p ^ 2 := by
  obtain ⟨a, ha, b, hb, h00, -, -, h11⟩ := inUCModel_implies_evansSingleCell hp huc true
  have ha0 : 0 ≤ a := ha.1
  have hb0 : 0 ≤ b := hb.1
  have h1a : 0 ≤ 1 - a := by linarith [ha.2]
  have h1b : 0 ≤ 1 - b := by linarith [hb.2]
  have hq0 : 0 ≤ p (true, false, false) := hp.1 _
  have hr0 : 0 ≤ p (true, true, true) := hp.1 _
  have hs1 : Real.sqrt (p (true, false, false)) ≤ Real.sqrt a * Real.sqrt b := by
    calc Real.sqrt (p (true, false, false)) ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt h00
      _ = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha0 b
  have hs2 : Real.sqrt (p (true, true, true)) ≤ Real.sqrt (1 - a) * Real.sqrt (1 - b) := by
    calc Real.sqrt (p (true, true, true)) ≤ Real.sqrt ((1 - a) * (1 - b)) := Real.sqrt_le_sqrt h11
      _ = Real.sqrt (1 - a) * Real.sqrt (1 - b) := Real.sqrt_mul h1a (1 - b)
  have hsum : Real.sqrt (p (true, false, false)) + Real.sqrt (p (true, true, true)) ≤ 1 :=
    le_trans (add_le_add hs1 hs2) (sqrt_mul_add_sqrt_mul_le_one ⟨ha0, ha.2⟩ ⟨hb0, hb.2⟩)
  have hstep : 2 * (Real.sqrt (p (true, false, false)) * Real.sqrt (p (true, true, true))) ≤
      1 - p (true, false, false) - p (true, true, true) := by
    have hsq2 : (Real.sqrt (p (true, false, false)) + Real.sqrt (p (true, true, true))) ^ 2 ≤
        (1 : ℝ) ^ 2 := by
      have := mul_self_le_mul_self (by positivity) hsum
      simpa [pow_two] using this
    nlinarith [hsq2, Real.sq_sqrt hq0, Real.sq_sqrt hr0]
  have hsq : (2 * (Real.sqrt (p (true, false, false)) * Real.sqrt (p (true, true, true)))) ^ 2 ≤
      (1 - p (true, false, false) - p (true, true, true)) ^ 2 := by
    have := mul_self_le_mul_self (by positivity) hstep
    simpa [pow_two] using this
  have hprod : (2 * (Real.sqrt (p (true, false, false)) * Real.sqrt (p (true, true, true)))) ^ 2 =
      4 * p (true, false, false) * p (true, true, true) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hq0, Real.sq_sqrt hr0]
    ring
  rw [sppR]
  linarith [hsq, hprod]

/-!
## The piles that split between the two arms

Of the sixteen piles, four have `Z(1) = 0` and `Y(1) = 1`: those with `Z`-response type
`(z₀, 0)` and `Y`-response type `(y₀, 1)`. Each pours into the `X = 0` cell `(y₀, z₀)` and
into the `X = 1` cell `(1, 0)`, that is into `p₆`. Their total mass is
`P(Z(1) = 0) · P(Y(1) = 1)`, and the parts sent to arm `0` land in `p₁`, `p₂`, `p₃` and `p₄`.
-/

/-- `P(rZ(1) = z)`, the interventional marginal of `Z` in arm `1`. -/
def arm1MassZ (α : RespZ Bool Bool → ℝ) (z : Bool) : ℝ := ∑ z₀ : Bool, α (mkRespZ z₀ z)

/-- `P(rY(1) = y)`, the interventional marginal of `Y` in arm `1`. -/
def arm1MassY (β : RespY Bool Bool → ℝ) (y : Bool) : ℝ := ∑ y₀ : Bool, β (mkRespY y₀ y)

/-- The mass that the pile `(Z = (z₀, 0), Y = (y₀, 1))` pours into arm `x`. -/
def regionPour (α : RespZ Bool Bool → ℝ) (β : RespY Bool Bool → ℝ)
    (q : RespZ Bool Bool × RespY Bool Bool → Bool → ℝ) (z₀ y₀ : Bool) (x : Bool) : ℝ :=
  α (mkRespZ z₀ false) * β (mkRespY y₀ true) * q (mkRespZ z₀ false, mkRespY y₀ true) x

/-- The two interventional marginals of a distribution of `Z`-response types sum to one. -/
lemma sum_arm1MassZ (α : RespZ Bool Bool → ℝ) (hα : α ∈ stdSimplex ℝ (RespZ Bool Bool)) :
    arm1MassZ α true + arm1MassZ α false = 1 := by
  have h := hα.2
  rw [← Equiv.sum_comp respZEquiv.symm, Fintype.sum_prod_type] at h
  simp only [respZEquiv, Equiv.coe_fn_symm_mk] at h
  simp only [Fintype.sum_bool] at h
  rw [arm1MassZ, arm1MassZ, Fintype.sum_bool, Fintype.sum_bool]
  linarith

/-- The two interventional marginals of a distribution of `Y`-response types sum to one. -/
lemma sum_arm1MassY (β : RespY Bool Bool → ℝ) (hβ : β ∈ stdSimplex ℝ (RespY Bool Bool)) :
    arm1MassY β true + arm1MassY β false = 1 := by
  have h := hβ.2
  rw [← Equiv.sum_comp respYEquiv.symm, Fintype.sum_prod_type] at h
  simp only [respYEquiv, Equiv.coe_fn_symm_mk] at h
  simp only [Fintype.sum_bool] at h
  rw [arm1MassY, arm1MassY, Fintype.sum_bool, Fintype.sum_bool]
  linarith

lemma arm1MassZ_nonneg {α : RespZ Bool Bool → ℝ} (hα : ∀ rZ, 0 ≤ α rZ) (z : Bool) :
    0 ≤ arm1MassZ α z :=
  Finset.sum_nonneg fun z₀ _ => hα (mkRespZ z₀ z)

lemma arm1MassY_nonneg {β : RespY Bool Bool → ℝ} (hβ : ∀ rY, 0 ≤ β rY) (y : Bool) :
    0 ≤ arm1MassY β y :=
  Finset.sum_nonneg fun y₀ _ => hβ (mkRespY y₀ y)

/-- The sum defining a cell of arm `1`, with the response types expanded into their two
values: the piles that can reach `(1, y, z)` are those with `Z(1) = z` and `Y(1) = y`. -/
lemma ucForward_true (α : RespZ Bool Bool → ℝ) (β : RespY Bool Bool → ℝ)
    (q : RespZ Bool Bool × RespY Bool Bool → Bool → ℝ) (y z : Bool) :
    ucForward α β q (true, y, z) =
      ∑ z₀ : Bool, ∑ y₀ : Bool,
        α (mkRespZ z₀ z) * β (mkRespY y₀ y) * q (mkRespZ z₀ z, mkRespY y₀ y) true := by
  have heq : ∀ a b : Bool, mkRespY a b = mkRespZ a b := fun _ _ => rfl
  dsimp only [ucForward]
  simp only [← Equiv.sum_comp respZEquiv.symm, Fintype.sum_prod_type, respZEquiv,
    Equiv.coe_fn_symm_mk, mkRespZ_true]
  cases y <;> cases z <;> simp only [heq] <;> simp

/-- The same for a cell of arm `0`. -/
lemma ucForward_false (α : RespZ Bool Bool → ℝ) (β : RespY Bool Bool → ℝ)
    (q : RespZ Bool Bool × RespY Bool Bool → Bool → ℝ) (y z : Bool) :
    ucForward α β q (false, y, z) =
      ∑ z₁ : Bool, ∑ y₁ : Bool,
        α (mkRespZ z z₁) * β (mkRespY y y₁) * q (mkRespZ z z₁, mkRespY y y₁) false := by
  have heq : ∀ a b : Bool, mkRespY a b = mkRespZ a b := fun _ _ => rfl
  dsimp only [ucForward]
  simp only [← Equiv.sum_comp respZEquiv.symm, Fintype.sum_prod_type, respZEquiv,
    Equiv.coe_fn_symm_mk, mkRespZ_false]
  cases y <;> cases z <;> simp only [heq] <;> simp

/-- Evans's single-cell bound in arm `1`: a cell of arm `1` weighs no more than the product
of the two interventional marginals that index it. -/
lemma ucForward_arm1_le {α : RespZ Bool Bool → ℝ} {β : RespY Bool Bool → ℝ} {q}
    (hα : ∀ rZ, 0 ≤ α rZ) (hβ : ∀ rY, 0 ≤ β rY)
    (hq : ∀ r, q r ∈ stdSimplex ℝ Bool) (y z : Bool) :
    ucForward α β q (true, y, z) ≤ arm1MassZ α z * arm1MassY β y := by
  rw [ucForward_true]
  calc ∑ z₀ : Bool, ∑ y₀ : Bool,
        α (mkRespZ z₀ z) * β (mkRespY y₀ y) * q (mkRespZ z₀ z, mkRespY y₀ y) true
      ≤ ∑ z₀ : Bool, ∑ y₀ : Bool, α (mkRespZ z₀ z) * β (mkRespY y₀ y) := by
        refine Finset.sum_le_sum fun z₀ _ => Finset.sum_le_sum fun y₀ _ => ?_
        have h1 : q (mkRespZ z₀ z, mkRespY y₀ y) true ≤ 1 := by
          have hs := (hq (mkRespZ z₀ z, mkRespY y₀ y)).2
          rw [Fintype.sum_bool] at hs
          linarith [(hq (mkRespZ z₀ z, mkRespY y₀ y)).1 false]
        nlinarith [mul_nonneg (hα (mkRespZ z₀ z)) (hβ (mkRespY y₀ y))]
    _ = arm1MassZ α z * arm1MassY β y := by
        rw [arm1MassZ, arm1MassY, Finset.sum_mul_sum]

/-- Each of the four piles splits between the cell carrying its own labels in arm `0` and
the cell `p(1,1,0)`; this is its part in arm `0`. -/
lemma regionPour_le_cell {α : RespZ Bool Bool → ℝ} {β : RespY Bool Bool → ℝ} {q}
    (hα : ∀ rZ, 0 ≤ α rZ) (hβ : ∀ rY, 0 ≤ β rY) (hq0 : ∀ r x, 0 ≤ q r x)
    (z₀ y₀ : Bool) :
    regionPour α β q z₀ y₀ false ≤ ucForward α β q (false, y₀, z₀) := by
  have hnn : ∀ z₁ y₁ : Bool, 0 ≤ α (mkRespZ z₀ z₁) * β (mkRespY y₀ y₁) *
      q (mkRespZ z₀ z₁, mkRespY y₀ y₁) false :=
    fun z₁ y₁ => mul_nonneg (mul_nonneg (hα _) (hβ _)) (hq0 _ false)
  have hsingle : regionPour α β q z₀ y₀ false ≤
      ∑ y₁ : Bool, α (mkRespZ z₀ false) * β (mkRespY y₀ y₁) *
        q (mkRespZ z₀ false, mkRespY y₀ y₁) false :=
    Finset.single_le_sum (f := fun y₁ : Bool => α (mkRespZ z₀ false) * β (mkRespY y₀ y₁) *
        q (mkRespZ z₀ false, mkRespY y₀ y₁) false) (fun y₁ _ => hnn false y₁)
      (Finset.mem_univ true)
  have hdouble : (∑ y₁ : Bool, α (mkRespZ z₀ false) * β (mkRespY y₀ y₁) *
        q (mkRespZ z₀ false, mkRespY y₀ y₁) false) ≤
      ∑ z₁ : Bool, ∑ y₁ : Bool, α (mkRespZ z₀ z₁) * β (mkRespY y₀ y₁) *
        q (mkRespZ z₀ z₁, mkRespY y₀ y₁) false :=
    Finset.single_le_sum (f := fun z₁ : Bool => ∑ y₁ : Bool, α (mkRespZ z₀ z₁) *
        β (mkRespY y₀ y₁) * q (mkRespZ z₀ z₁, mkRespY y₀ y₁) false)
      (fun z₁ _ => Finset.sum_nonneg fun y₁ _ => hnn z₁ y₁) (Finset.mem_univ false)
  rw [ucForward_false]
  exact le_trans hsingle hdouble

/-- The part of a pile in arm `0` is at most the whole pile. -/
lemma regionPour_le_mul {α : RespZ Bool Bool → ℝ} {β : RespY Bool Bool → ℝ} {q}
    (hα : ∀ rZ, 0 ≤ α rZ) (hβ : ∀ rY, 0 ≤ β rY)
    (hq : ∀ r, q r ∈ stdSimplex ℝ Bool) (z₀ y₀ : Bool) :
    regionPour α β q z₀ y₀ false ≤ α (mkRespZ z₀ false) * β (mkRespY y₀ true) := by
  have h1 : q (mkRespZ z₀ false, mkRespY y₀ true) false ≤ 1 := by
    have hs := (hq (mkRespZ z₀ false, mkRespY y₀ true)).2
    rw [Fintype.sum_bool] at hs
    linarith [(hq (mkRespZ z₀ false, mkRespY y₀ true)).1 true]
  have h2 : 0 ≤ α (mkRespZ z₀ false) * β (mkRespY y₀ true) := mul_nonneg (hα _) (hβ _)
  rw [regionPour]
  nlinarith

/-- The four piles `(Z = (z₀, 0), Y = (y₀, 1))` have total mass `P(Z(1)=0) P(Y(1)=1)`: a
pile's two bins are determined by its labels, so its two parts sum to its mass. -/
lemma sum_regionPour {α : RespZ Bool Bool → ℝ} {β : RespY Bool Bool → ℝ} {q}
    (hq : ∀ r, q r ∈ stdSimplex ℝ Bool) :
    (∑ z₀ : Bool, ∑ y₀ : Bool, regionPour α β q z₀ y₀ false) +
        ucForward α β q (true, true, false) =
      arm1MassZ α false * arm1MassY β true := by
  have hqsum : ∀ z₀ y₀ : Bool,
      q (mkRespZ z₀ false, mkRespY y₀ true) false +
        q (mkRespZ z₀ false, mkRespY y₀ true) true = 1 := by
    intro z₀ y₀
    have h := (hq (mkRespZ z₀ false, mkRespY y₀ true)).2
    rw [Fintype.sum_bool] at h
    linarith
  calc (∑ z₀ : Bool, ∑ y₀ : Bool, regionPour α β q z₀ y₀ false) +
        ucForward α β q (true, true, false)
      = ∑ z₀ : Bool, ∑ y₀ : Bool, (regionPour α β q z₀ y₀ false +
          α (mkRespZ z₀ false) * β (mkRespY y₀ true) *
            q (mkRespZ z₀ false, mkRespY y₀ true) true) := by
        rw [ucForward_true]
        simp_rw [← Finset.sum_add_distrib]
    _ = ∑ z₀ : Bool, ∑ y₀ : Bool, α (mkRespZ z₀ false) * β (mkRespY y₀ true) := by
        refine Finset.sum_congr rfl fun z₀ _ => Finset.sum_congr rfl fun y₀ _ => ?_
        rw [regionPour, ← mul_add, hqsum z₀ y₀, mul_one]
    _ = arm1MassZ α false * arm1MassY β true := by
        rw [arm1MassZ, arm1MassY, Finset.sum_mul_sum]

/-- **The real arithmetic of SPP's chain (B26)–(B32).** If `X = x₁ + x₂ + V`, the two parts
`x₁`, `x₂` are bounded by `M` and their product by `V² / 4`, and `V ≤ G`, then
`4 M X ≤ (G + 2M)²`. -/
lemma spp_core {G M x₁ x₂ V X : ℝ} (hX : X = x₁ + x₂ + V) (hV : 4 * x₁ * x₂ ≤ V ^ 2)
    (hV0 : 0 ≤ V) (hGV : V ≤ G) (hM0 : 0 ≤ M) (hx₁ : x₁ ≤ M) (hx₂ : x₂ ≤ M) :
    0 ≤ (G + 2 * M) ^ 2 - 4 * M * X := by
  have h1 : 0 ≤ 4 * (M - x₁) * (M - x₂) := by
    have h := mul_nonneg (sub_nonneg.2 hx₁) (sub_nonneg.2 hx₂)
    nlinarith
  have h2 : 0 ≤ V ^ 2 - 4 * x₁ * x₂ := by linarith
  have h3 : 0 ≤ (G - V) * (G + V + 4 * M) :=
    mul_nonneg (sub_nonneg.2 hGV) (by linarith)
  nlinarith [h1, h2, h3, hX]

/-- The square-root step of the chain: if `X + X' ≤ R`, `0 ≤ X` and `q₅ q₈ ≤ X X'`, then
`R - 2X ≤ √(R² - 4 q₅ q₈)`. -/
private lemma sub_two_mul_le_sqrt {R X X' q₅ q₈ : ℝ} (hX0 : 0 ≤ X) (hR : X + X' ≤ R)
    (hprod : q₅ * q₈ ≤ X * X') :
    R - 2 * X ≤ Real.sqrt (R ^ 2 - 4 * q₅ * q₈) := by
  have h4 : X * X' ≤ X * (R - X) :=
    mul_le_mul_of_nonneg_left (by linarith) hX0
  have h1 : (R - 2 * X) ^ 2 ≤ R ^ 2 - 4 * q₅ * q₈ := by nlinarith
  have h2 : 0 ≤ R ^ 2 - 4 * q₅ * q₈ := le_trans (sq_nonneg (R - 2 * X)) h1
  by_cases h : R - 2 * X ≤ 0
  · linarith [Real.sqrt_nonneg (R ^ 2 - 4 * q₅ * q₈)]
  · exact (Real.le_sqrt (not_le.1 h).le h2).2 h1

/-- The masses of the eight cells of a distribution on the binary cube add up to one. -/
lemma sum_cells_eq_one {p : BinCubeDist} (hp : p ∈ stdSimplex ℝ (Bool × Bool × Bool)) :
    p (false, false, false) + p (false, false, true) + p (false, true, false) +
        p (false, true, true) + p (true, false, false) + p (true, false, true) +
        p (true, true, false) + p (true, true, true) = 1 := by
  rw [← hp.2, sum_bool_triple]

set_option maxHeartbeats 1000000 in
/-- **SPP Theorem 1 in the bilinear form.** For any `α`, `β` and `q`, the forward map
`ucForward α β q` satisfies `W ≥ 0`. -/
theorem sppW_bilinear_nonneg {α : RespZ Bool Bool → ℝ} {β : RespY Bool Bool → ℝ}
    {q : RespZ Bool Bool × RespY Bool Bool → Bool → ℝ}
    (hα : α ∈ stdSimplex ℝ (RespZ Bool Bool)) (hβ : β ∈ stdSimplex ℝ (RespY Bool Bool))
    (hq : ∀ r, q r ∈ stdSimplex ℝ Bool) :
    0 ≤ sppW (ucForward α β q) := by
  have hα0 : ∀ rZ, 0 ≤ α rZ := hα.1
  have hβ0 : ∀ rY, 0 ≤ β rY := hβ.1
  have hq0 : ∀ r x, 0 ≤ q r x := fun r x => (hq r).1 x
  have hmem : ucForward α β q ∈ stdSimplex ℝ (Bool × Bool × Bool) :=
    ucForward_mem_stdSimplex hα hβ hq
  -- the total mass `X = P(Z(1) = 0) P(Y(1) = 1)` of the four piles that reach `p₆`
  set X : ℝ := arm1MassZ α false * arm1MassY β true with hX
  set X' : ℝ := arm1MassZ α true * arm1MassY β false with hX'
  set x₁ : ℝ := regionPour α β q false false false with hx₁
  set x₂ : ℝ := regionPour α β q true true false with hx₂
  set x₃ : ℝ := regionPour α β q false true false with hx₃
  set x₄ : ℝ := regionPour α β q true false false with hx₄
  set V : ℝ := X - x₁ - x₂ with hV
  have hZ1 : arm1MassZ α true + arm1MassZ α false = 1 := sum_arm1MassZ α hα
  have hY1 : arm1MassY β true + arm1MassY β false = 1 := sum_arm1MassY β hβ
  have hX0 : 0 ≤ X := by rw [hX]; exact mul_nonneg (arm1MassZ_nonneg hα0 false) (arm1MassY_nonneg hβ0 true)
  have hx₁0 : 0 ≤ x₁ := by
    rw [hx₁, regionPour]
    exact mul_nonneg (mul_nonneg (hα0 _) (hβ0 _)) (hq0 _ false)
  have hx₂0 : 0 ≤ x₂ := by
    rw [hx₂, regionPour]
    exact mul_nonneg (mul_nonneg (hα0 _) (hβ0 _)) (hq0 _ false)
  have hx₃0 : 0 ≤ x₃ := by
    rw [hx₃, regionPour]
    exact mul_nonneg (mul_nonneg (hα0 _) (hβ0 _)) (hq0 _ false)
  have hx₄0 : 0 ≤ x₄ := by
    rw [hx₄, regionPour]
    exact mul_nonneg (mul_nonneg (hα0 _) (hβ0 _)) (hq0 _ false)
  -- the cells
  have h5 : ucForward α β q (true, false, false) ≤ arm1MassZ α false * arm1MassY β false :=
    ucForward_arm1_le hα0 hβ0 hq false false
  have h8 : ucForward α β q (true, true, true) ≤ arm1MassZ α true * arm1MassY β true :=
    ucForward_arm1_le hα0 hβ0 hq true true
  have hx1le : x₁ ≤ ucForward α β q (false, false, false) := by
    rw [hx₁]; exact regionPour_le_cell hα0 hβ0 hq0 false false
  have hx2le : x₂ ≤ ucForward α β q (false, true, true) := by
    rw [hx₂]; exact regionPour_le_cell hα0 hβ0 hq0 true true
  have hx3le : x₃ ≤ ucForward α β q (false, true, false) := by
    rw [hx₃]; exact regionPour_le_cell hα0 hβ0 hq0 false true
  have hx4le : x₄ ≤ ucForward α β q (false, false, true) := by
    rw [hx₄]; exact regionPour_le_cell hα0 hβ0 hq0 true false
  -- `R = G + M + m + p(1,0,1)`
  have hR : sppR (ucForward α β q) = sppG (ucForward α β q) + sppMax (ucForward α β q) +
      sppMin (ucForward α β q) + ucForward α β q (true, false, true) := by
    have hsum := sum_cells_eq_one hmem
    have hmm := max_add_min (ucForward α β q (false, false, false))
      (ucForward α β q (false, true, true))
    rw [sppR, sppG, sppMax, sppMin]
    linarith
  have hM0 : 0 ≤ sppMax (ucForward α β q) := by
    rw [sppMax]
    exact le_trans (hmem.1 _) (le_max_left _ _)
  -- `X + X' ≤ R`
  have hRge : X + X' ≤ sppR (ucForward α β q) := by
    rw [hX, hX', sppR]
    nlinarith [h5, h8, hZ1, hY1]
  have hprod : ucForward α β q (true, false, false) * ucForward α β q (true, true, true) ≤
      X * X' := by
    rw [hX, hX']
    nlinarith [h5, h8, hmem.1 (true, false, false), hmem.1 (true, true, true),
      mul_nonneg (arm1MassZ_nonneg hα0 false) (arm1MassY_nonneg hβ0 false),
      mul_nonneg (arm1MassZ_nonneg hα0 true) (arm1MassY_nonneg hβ0 true)]
  have hD : sppR (ucForward α β q) - 2 * X ≤ sppD (ucForward α β q) := by
    rw [sppD]
    exact sub_two_mul_le_sqrt hX0 hRge hprod
  -- the four parts add up to `X`
  have hXsum : X = x₁ + x₂ + x₃ + x₄ + ucForward α β q (true, true, false) := by
    have h := sum_regionPour (α := α) (β := β) (q := q) hq
    simp only [Fintype.sum_bool] at h
    rw [← hx₁, ← hx₂, ← hx₃, ← hx₄, ← hX] at h
    linarith
  -- Cauchy–Schwarz on the `p₁` and `p₄` parts
  have hcs : Real.sqrt x₁ + Real.sqrt x₂ ≤ Real.sqrt X := by
    have h1 : Real.sqrt x₁ ≤ Real.sqrt (α (mkRespZ false false) * β (mkRespY false true)) :=
      Real.sqrt_le_sqrt (by rw [hx₁]; exact regionPour_le_mul hα0 hβ0 hq false false)
    have h2 : Real.sqrt x₂ ≤ Real.sqrt (α (mkRespZ true false) * β (mkRespY true true)) :=
      Real.sqrt_le_sqrt (by rw [hx₂]; exact regionPour_le_mul hα0 hβ0 hq true true)
    have h3 : Real.sqrt (α (mkRespZ false false) * β (mkRespY false true)) +
        Real.sqrt (α (mkRespZ true false) * β (mkRespY true true)) ≤
        Real.sqrt ((α (mkRespZ false false) + α (mkRespZ true false)) *
          (β (mkRespY false true) + β (mkRespY true true))) :=
      sqrt_mul_add_sqrt_mul_le_sqrt_mul (hα0 _) (hβ0 _) (hα0 _) (hβ0 _)
    rw [hX, arm1MassZ, arm1MassY, Fintype.sum_bool, Fintype.sum_bool]
    calc Real.sqrt x₁ + Real.sqrt x₂
        ≤ Real.sqrt (α (mkRespZ false false) * β (mkRespY false true)) +
            Real.sqrt (α (mkRespZ true false) * β (mkRespY true true)) := add_le_add h1 h2
      _ ≤ Real.sqrt ((α (mkRespZ false false) + α (mkRespZ true false)) *
            (β (mkRespY false true) + β (mkRespY true true))) := h3
      _ = Real.sqrt ((α (mkRespZ true false) + α (mkRespZ false false)) *
            (β (mkRespY true true) + β (mkRespY false true))) := by
          congr 1
          ring
  have hV2 : 4 * x₁ * x₂ ≤ V ^ 2 := by
    rw [hV]
    have hsq2 : (Real.sqrt x₁ + Real.sqrt x₂) ^ 2 ≤ X := by
      have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ Real.sqrt x₁ + Real.sqrt x₂) hcs 2
      simpa [Real.sq_sqrt hX0] using h
    have hexp : (Real.sqrt x₁ + Real.sqrt x₂) ^ 2 =
        x₁ + x₂ + 2 * Real.sqrt (x₁ * x₂) := by
      have h2 : 2 * Real.sqrt x₁ * Real.sqrt x₂ = 2 * Real.sqrt (x₁ * x₂) := by
        rw [mul_assoc, Real.sqrt_mul hx₁0 x₂]
      rw [add_sq, Real.sq_sqrt hx₁0, Real.sq_sqrt hx₂0]
      linarith
    have h2s : 2 * Real.sqrt (x₁ * x₂) ≤ X - x₁ - x₂ := by linarith
    have h4 : 4 * x₁ * x₂ = (2 * Real.sqrt (x₁ * x₂)) ^ 2 := by
      have h := Real.sq_sqrt (mul_nonneg hx₁0 hx₂0)
      nlinarith [h]
    rw [h4]
    have := mul_self_le_mul_self (by positivity) h2s
    simpa [pow_two] using this
  -- the chain
  have hx6 : 0 ≤ ucForward α β q (true, true, false) := ucForward_nonneg hα0 hβ0 hq0 _
  have hV0 : 0 ≤ V := by rw [hV]; linarith [hXsum, hx₃0, hx₄0, hx6]
  have hGV : V ≤ sppG (ucForward α β q) := by
    rw [hV, sppG]
    linarith [hXsum, hx3le, hx4le]
  have hx1M : x₁ ≤ sppMax (ucForward α β q) := by
    rw [sppMax]
    exact le_trans hx1le (le_max_left _ _)
  have hx2M : x₂ ≤ sppMax (ucForward α β q) := by
    rw [sppMax]
    exact le_trans hx2le (le_max_right _ _)
  have hcore : 0 ≤ (sppG (ucForward α β q) + 2 * sppMax (ucForward α β q)) ^ 2 -
      4 * sppMax (ucForward α β q) * X :=
    spp_core (G := sppG (ucForward α β q)) (M := sppMax (ucForward α β q)) (x₁ := x₁)
      (x₂ := x₂) (V := V) (X := X) (by rw [hV]; ring) hV2 hV0 hGV hM0 hx1M hx2M
  have hfin : (sppG (ucForward α β q) + 2 * sppMax (ucForward α β q)) ^ 2 -
      4 * sppMax (ucForward α β q) * X ≤ sppW (ucForward α β q) := by
    rw [sppW]
    nlinarith [hD, hR, hM0]
  linarith [hcore, hfin]

/-- **SPP Theorem 1.** Every binary UC distribution satisfies `W ≥ 0`, where `W` is the
witness of Sihag, Patra and Pan (2026), arXiv:2612.00261. -/
theorem uc_spp_witness_nonneg {p : BinCubeDist}
    (_hp : p ∈ stdSimplex ℝ (Bool × Bool × Bool)) (huc : InUCModel p) :
    0 ≤ sppW p := by
  obtain ⟨α, hα, β, hβ, q, hq, rfl⟩ := (inUCModel_iff_inUCBilinear).1 huc
  exact sppW_bilinear_nonneg hα hβ hq

/-!
## The bound is attained

The witness is not only nonnegative: at the point mass `p₇ = 1` it is zero, so no smaller
bound of this shape holds. That distribution is UC, since the two piles `α = δ_{(0,1)}` and
`β = δ_{(0,0)}`, poured always into arm `1`, put their whole mass in the cell `(1, 0, 1)`.
-/

/-- The point mass at `(1, 0, 1)`, the distribution with `p₇ = 1`. -/
def pPoint : BinCubeDist := fun xyz => if xyz = (true, false, true) then 1 else 0

lemma pPoint_mem_stdSimplex : pPoint ∈ stdSimplex ℝ (Bool × Bool × Bool) := by
  refine ⟨fun xyz => ?_, ?_⟩
  · rw [pPoint]; split_ifs <;> norm_num
  · rw [sum_bool_triple]; simp [pPoint]

lemma pPoint_inUCModel : InUCModel pPoint := by
  rw [inUCModel_iff_inUCBilinear]
  refine ⟨fun rZ => if rZ true = true ∧ rZ false = false then 1 else 0, ?_,
    fun rY => if rY true = false ∧ rY false = false then 1 else 0, ?_,
    fun _ x => if x = true then 1 else 0, ?_, ?_⟩
  · refine ⟨fun rZ => ?_, ?_⟩
    · dsimp only
      split_ifs <;> norm_num
    · rw [← Equiv.sum_comp respZEquiv.symm, Fintype.sum_prod_type]
      simp only [respZEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_bool, mkRespZ_true, mkRespZ_false]
      norm_num
  · refine ⟨fun rY => ?_, ?_⟩
    · dsimp only
      split_ifs <;> norm_num
    · rw [← Equiv.sum_comp respYEquiv.symm, Fintype.sum_prod_type]
      simp only [respYEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_bool, mkRespY_true, mkRespY_false]
      norm_num
  · intro r
    refine ⟨fun x => ?_, ?_⟩
    · dsimp only
      split_ifs <;> norm_num
    · rw [Fintype.sum_bool]
      simp
  · funext xyz
    obtain ⟨x, y, z⟩ := xyz
    dsimp only [ucForward]
    rw [← Equiv.sum_comp respZEquiv.symm, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp respYEquiv.symm, Fintype.sum_prod_type]
    simp only [respZEquiv, respYEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_bool, mkRespZ_true,
      mkRespZ_false, mkRespY_true, mkRespY_false, pPoint]
    cases x <;> cases y <;> cases z <;> norm_num

/-- The bound is attained: the point mass at `(1, 0, 1)` is UC and its witness
is zero. The paper notes the same example. -/
theorem sppW_pointMass : ∃ p ∈ stdSimplex ℝ (Bool × Bool × Bool), InUCModel p ∧ sppW p = 0 := by
  refine ⟨pPoint, pPoint_mem_stdSimplex, pPoint_inUCModel, ?_⟩
  rw [sppW, sppR, sppD, sppMax, sppMin, sppG]
  norm_num [pPoint]

end BinaryCubeWitness

end UCConstraints
