/-
Copyright (c) 2026 Michael C. Sachs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UCConstraints.BilinearReduction
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Piles and bins: the cut inequalities

The previous chapter reduced the UC model to the finite form `p = ucForward α β q`. This
chapter removes the conditional distributions `q` when `X` is binary, leaving conditions on
`α` and `β` alone.

## The pouring problem

Fix `α` and `β`. Each pair of response types `(rZ, rY)` is a pile of mass
`α(rZ) · β(rY)`, and each observed cell is a bin. With `X` binary, the pile `(rZ, rY)` can
reach exactly two bins:

* the `X = 0` bin `(0, rY(0), rZ(0))`, and
* the `X = 1` bin `(1, rY(1), rZ(1))`.

Conversely, the two bins determine the pile: `rZ` is fixed by `rZ(0)` and `rZ(1)`, and
`rY` by `rY(0)` and `rY(1)`. So the piles are the entries of a table whose rows are the
`X = 0` cells `(y₀, z₀)`, whose columns are the `X = 1` cells `(y₁, z₁)`, and whose entry in
row `(y₀, z₀)` and column `(y₁, z₁)` has mass `α(z₀, z₁) · β(y₀, y₁)`. Choosing `q` means
choosing how much of each entry goes to its row's bin; the rest goes to its column's bin.
The question "is there a `q` with `p = ucForward α β q`?" becomes a *transportation problem
with capacities*: find a table `A` with `0 ≤ A ≤ (entry masses)`, prescribed row sums (the
`X = 0` cells of `p`) and prescribed column sums (what the `X = 1` cells of `p` leave over).

## Hall's condition

When can piles be poured to fill every bin exactly? An obvious obstruction is a set of bins
that some piles cannot escape: if every bin a pile can reach lies in a set `W`, then the
pile must end up in `W`, so the trapped piles together must weigh no more than `W` holds.
The max-flow min-cut theorem, here in the form of Hall's marriage condition, says that these
obstructions are the only ones. A set of bins is a pair `(E₀, E₁)`: a set `E₀` of `(y, z)`
cells in the `X = 0` arm and a set `E₁` in the `X = 1` arm. A pile is trapped when its
`X = 0` bin is in `E₀` and its `X = 1` bin is in `E₁`. (`E₀` and `E₁` are sets of observed
cells; they have nothing to do with the unobserved variables `U₁` and `U₂`.) In terms of
potential outcomes, the trapped piles are the event that `(Y(0), Z(0)) ∈ E₀` and
`(Y(1), Z(1)) ∈ E₁`, and the cut inequality reads

`∑ over (y₀, z₀) ∈ E₀ and (y₁, z₁) ∈ E₁ of α(z₀, z₁) · β(y₀, y₁) ≤ ∑ over E₀ of p(0, y, z) + ∑ over E₁ of p(1, y, z)`.

With `Y` and `Z` binary there are four cells per arm, so `2⁴ · 2⁴ = 256` such inequalities.

## Results

1. `transport_exists_iff_cuts`: the max-flow min-cut theorem for real-valued bipartite
   transportation problems with capacities, for any finite row and column sets.
2. `binary_transport_iff_cuts`: for fixed `α` and `β`, a suitable `q` exists exactly when all
   cut inequalities hold.
3. `binary_UC_iff_cuts`: for binary `X` and any finite `Y` and `Z`, `p` is in the UC model
   exactly when some `α` and `β` satisfy every cut inequality.

The conditional distributions of `X` have disappeared; what remains is a question about two
distributions on response types. The cut inequalities are bilinear in `(α, β)`, and the
existence question over `(α, β)` is what the later chapters study.
-/

namespace UCConstraints

/-!
## A threshold decomposition

The proof of the max-flow min-cut theorem below ends with a sum of the form
`∑ max(uᵢ + vⱼ, 0) · Cᵢⱼ`. To compare it with cut inequalities, each term `max(a - b, 0)` is
written as a sum over the gaps between consecutive values of a sorted list of thresholds
that contains `a` and `b`. Each gap contributes its length exactly when it lies between `b`
and `a`. Summing these "layers" over the gaps turns one inequality into a positive
combination of cut inequalities, one for each threshold. This is the finite form of the
layer-cake formula.
-/

section ThresholdDecomposition

/-- Adjacent pairs `(t_k, t_{k+1})` of a list of thresholds. -/
def adjPairs : List ℝ → List (ℝ × ℝ)
  | [] => []
  | [_] => []
  | t :: s :: rest => (t, s) :: adjPairs (s :: rest)

lemma adjPairs_le {L : List ℝ} (hL : L.Pairwise (· ≤ ·)) :
    ∀ p ∈ adjPairs L, p.1 ≤ p.2 := by
  induction L with
  | nil => simp [adjPairs]
  | cons t rest ih =>
    cases rest with
    | nil => simp [adjPairs]
    | cons s rest' =>
      intro p hp
      simp only [adjPairs, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact (List.pairwise_cons.1 hL).1 s List.mem_cons_self
      · exact ih (List.pairwise_cons.1 hL).2 p hp'

lemma adjPairs_ge_head (t₀ : ℝ) (ts : List ℝ)
    (hL : (t₀ :: ts).Pairwise (· ≤ ·)) :
    ∀ p ∈ adjPairs (t₀ :: ts), t₀ ≤ p.1 := by
  induction ts generalizing t₀ with
  | nil => simp [adjPairs]
  | cons t₁ rest ih =>
    intro p hp
    simp only [adjPairs, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact le_rfl
    · have ht01 : t₀ ≤ t₁ := (List.pairwise_cons.1 hL).1 t₁ List.mem_cons_self
      exact le_trans ht01 (ih t₁ (List.pairwise_cons.1 hL).2 p hp')

lemma sum_adjPairs_lt {t₀ : ℝ} {ts : List ℝ}
    (hL : (t₀ :: ts).Pairwise (· ≤ ·)) {a : ℝ} (ha : a ∈ t₀ :: ts) :
    t₀ + ((adjPairs (t₀ :: ts)).map fun p => if p.1 < a then p.2 - p.1 else 0).sum = a := by
  induction ts generalizing t₀ with
  | nil =>
    simp only [List.mem_singleton] at ha
    rw [ha]
    simp [adjPairs]
  | cons t₁ rest ih =>
    have hL' : (t₁ :: rest).Pairwise (· ≤ ·) := (List.pairwise_cons.1 hL).2
    have ht01 : t₀ ≤ t₁ := (List.pairwise_cons.1 hL).1 t₁ List.mem_cons_self
    simp only [adjPairs, List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 ha with h_eq | ha'
    · have hzero : ((adjPairs (t₁ :: rest)).map fun p => if p.1 < t₀ then p.2 - p.1 else 0).sum = 0 := by
        refine List.sum_eq_zero ?_
        intro x hx
        simp only [List.mem_map] at hx
        rcases hx with ⟨p, hp, rfl⟩
        have hge := adjPairs_ge_head t₁ rest hL' p hp
        rw [if_neg (not_lt_of_ge (le_trans ht01 hge))]
      rw [h_eq, if_neg (lt_irrefl _), hzero]
      ring
    · by_cases hlt : t₀ < a
      · rw [if_pos hlt]
        have hrec := ih hL' ha'
        linarith
      · have ha_ge : t₀ ≤ a := by
          rcases List.mem_cons.1 ha' with rfl | hmem
          · exact ht01
          · exact le_trans ht01 ((List.pairwise_cons.1 hL').1 a hmem)
        have ha_eq : a = t₀ := le_antisymm (not_lt.1 hlt) ha_ge
        have hzero : ((adjPairs (t₁ :: rest)).map fun p => if p.1 < a then p.2 - p.1 else 0).sum = 0 := by
          refine List.sum_eq_zero ?_
          intro x hx
          simp only [List.mem_map] at hx
          rcases hx with ⟨p, hp, rfl⟩
          have hge := adjPairs_ge_head t₁ rest hL' p hp
          rw [if_neg (not_lt_of_ge (ha_eq ▸ le_trans ht01 hge))]
        rw [ha_eq, if_neg (lt_irrefl _)]
        rw [ha_eq] at hzero
        rw [hzero]
        ring

lemma sum_adjPairs_max {t₀ : ℝ} {ts : List ℝ}
    (hL : (t₀ :: ts).Pairwise (· ≤ ·)) {a b : ℝ} (ha : a ∈ t₀ :: ts) (hb : b ∈ t₀ :: ts) :
    ((adjPairs (t₀ :: ts)).map fun p => if p.1 < a ∧ ¬ p.1 < b then p.2 - p.1 else 0).sum =
      max (a - b) 0 := by
  induction ts generalizing t₀ a b with
  | nil =>
    simp only [List.mem_singleton] at ha hb
    rw [ha, hb]
    simp [adjPairs]
  | cons t₁ rest ih =>
    have hL' : (t₁ :: rest).Pairwise (· ≤ ·) := (List.pairwise_cons.1 hL).2
    have ht01 : t₀ ≤ t₁ := (List.pairwise_cons.1 hL).1 t₁ List.mem_cons_self
    simp only [adjPairs, List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hb with hb_eq | hb'
    · -- b = t₀
      rcases List.mem_cons.1 ha with ha_eq | ha'
      · have hzero : ((adjPairs (t₁ :: rest)).map fun p => if p.1 < a ∧ ¬ p.1 < b then p.2 - p.1 else 0).sum = 0 := by
          refine List.sum_eq_zero ?_
          intro x hx
          simp only [List.mem_map] at hx
          rcases hx with ⟨p, _, rfl⟩
          have heqab : a = b := ha_eq.trans hb_eq.symm
          simp [heqab]
        rw [ha_eq, hb_eq] at hzero ⊢
        rw [if_neg (fun h => lt_irrefl t₀ h.1), hzero]
        simp
      · have hcongr : (adjPairs (t₁ :: rest)).map (fun p => if p.1 < a ∧ ¬ p.1 < b then p.2 - p.1 else 0) =
            (adjPairs (t₁ :: rest)).map (fun p => if p.1 < a ∧ ¬ p.1 < t₁ then p.2 - p.1 else 0) := by
          refine List.map_congr_left fun p hp => ?_
          have hge := adjPairs_ge_head t₁ rest hL' p hp
          have h1 : ¬ p.1 < b := hb_eq ▸ not_lt_of_ge (le_trans ht01 hge)
          have h2 : ¬ p.1 < t₁ := not_lt_of_ge hge
          simp only [h1, h2]
        have hih := ih hL' ha' (List.mem_cons_self (a := t₁) (l := rest))
        rw [hcongr]
        rw [hih]
        have ha_ge1 : t₁ ≤ a := by
          rcases List.mem_cons.1 ha' with rfl | hmem
          · exact le_rfl
          · exact (List.pairwise_cons.1 hL').1 a hmem
        by_cases hlt : t₀ < a
        · rw [hb_eq, if_pos ⟨hlt, lt_irrefl _⟩, max_eq_left (sub_nonneg.2 ha_ge1),
            max_eq_left (sub_nonneg.2 (le_trans ht01 ha_ge1))]
          ring
        · have ha_eq : a = t₀ := le_antisymm (not_lt.1 hlt) (le_trans ht01 ha_ge1)
          have ht1_eq : t₁ = t₀ := le_antisymm (ha_eq ▸ ha_ge1) ht01
          rw [ha_eq, hb_eq, ht1_eq]
          simp
    · -- b ∈ t₁ :: rest
      rcases List.mem_cons.1 ha with ha_eq | ha'
      · -- a = t₀ ≤ b
        have hb_ge1 : t₁ ≤ b := by
          rcases List.mem_cons.1 hb' with rfl | hmem
          · exact le_rfl
          · exact (List.pairwise_cons.1 hL').1 b hmem
        have hzero : ((adjPairs (t₁ :: rest)).map fun p => if p.1 < a ∧ ¬ p.1 < b then p.2 - p.1 else 0).sum = 0 := by
          refine List.sum_eq_zero ?_
          intro x hx
          simp only [List.mem_map] at hx
          rcases hx with ⟨p, hp, rfl⟩
          have hge := adjPairs_ge_head t₁ rest hL' p hp
          rw [if_neg (fun h => (not_lt_of_ge (ha_eq ▸ le_trans ht01 hge)) h.1)]
        rw [ha_eq] at hzero ⊢
        rw [if_neg (fun h => lt_irrefl t₀ h.1), hzero, zero_add,
          max_eq_right (sub_nonpos.2 (le_trans ht01 hb_ge1))]
      · -- a, b ∈ t₁ :: rest
        by_cases htb : t₀ < b
        · rw [if_neg (fun h => h.2 htb), zero_add]
          exact ih hL' ha' hb'
        · have hb_ge1 : t₁ ≤ b := by
            rcases List.mem_cons.1 hb' with rfl | hmem
            · exact le_rfl
            · exact (List.pairwise_cons.1 hL').1 b hmem
          have hb_eq : b = t₀ := le_antisymm (not_lt.1 htb) (le_trans ht01 hb_ge1)
          have ht1_eq : t₁ = t₀ := le_antisymm (hb_eq ▸ hb_ge1) ht01
          have hcongr : (adjPairs (t₁ :: rest)).map (fun p => if p.1 < a ∧ ¬ p.1 < b then p.2 - p.1 else 0) =
              (adjPairs (t₁ :: rest)).map (fun p => if p.1 < a ∧ ¬ p.1 < t₁ then p.2 - p.1 else 0) := by
            refine List.map_congr_left fun p hp => ?_
            have hge := adjPairs_ge_head t₁ rest hL' p hp
            have h1 : ¬ p.1 < b := hb_eq ▸ not_lt_of_ge (le_trans ht01 hge)
            have h2 : ¬ p.1 < t₁ := not_lt_of_ge hge
            simp only [h1, h2]
          have hih := ih hL' ha' (List.mem_cons_self (a := t₁) (l := rest))
          rw [hcongr]
          rw [hih]
          have ha_ge1 : t₁ ≤ a := by
            rcases List.mem_cons.1 ha' with rfl | hmem
            · exact le_rfl
            · exact (List.pairwise_cons.1 hL').1 a hmem
          by_cases hta : t₀ < a
          · rw [hb_eq, if_pos ⟨hta, lt_irrefl _⟩, max_eq_left (sub_nonneg.2 ha_ge1),
              max_eq_left (sub_nonneg.2 (le_trans ht01 ha_ge1))]
            ring
          · have ha_eq : a = t₀ := le_antisymm (not_lt.1 hta) (le_trans ht01 ha_ge1)
            rw [ha_eq, hb_eq, ht1_eq]
            simp

private lemma list_map_sub_sum {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map f).sum - (L.map g).sum = (L.map fun p => f p - g p).sum := by
  induction L with
  | nil => simp
  | cons p ps ih => simp only [List.map_cons, List.sum_cons]; linarith

private lemma list_sum_nonpos (L : List ℝ) (hL : ∀ x ∈ L, x ≤ 0) : L.sum ≤ 0 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons]
    exact add_nonpos (hL x List.mem_cons_self) (ih fun y hy => hL y (List.mem_cons_of_mem _ hy))

end ThresholdDecomposition

/-!
## Max-flow min-cut for transportation problems

Rows `i ∈ I` must send out `r i`, columns `j ∈ J` must receive `c j`, and at most `C i j`
can go from `i` to `j`. Taking a set `S` of rows and a set `T` of columns, whatever the rows
in `S` send beyond what the columns in `T` can absorb must go along edges from `S` to the
complement of `T`. This gives the necessary condition

`∑ over S of r i - ∑ over T of c j ≤ ∑ over i ∈ S and j ∉ T of C i j`.

The theorem says it is also sufficient. The proof of sufficiency is by separation. The
achievable pairs of row and column sums form a compact convex set, the image of a box. If
`(r, c)` is not in it, the Hahn–Banach theorem gives weights `u` on rows and `v` on columns
that separate `(r, c)` from that set. The best table for these weights uses full capacity
where `u i + v j > 0` and nothing elsewhere, and the threshold decomposition splits the
resulting strict inequality into cut inequalities, one of which must fail.
-/

section BipartiteTransport

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- **Max-flow min-cut for transportation problems.** Given capacities `C i j ≥ 0` and
row and column totals `r`, `c` with the same sum, there is a table `0 ≤ A i j ≤ C i j` with
row sums `r` and column sums `c` if and only if every cut inequality holds: for all sets of
rows `S` and columns `T`, what `S` must send beyond what `T` receives fits through the edges
from `S` to the complement of `T`. -/
theorem transport_exists_iff_cuts
    (C : I → J → ℝ) (hC : ∀ i j, 0 ≤ C i j)
    (r : I → ℝ) (c : J → ℝ) (hsum : ∑ i, r i = ∑ j, c j) :
    (∃ A : I → J → ℝ,
      (∀ i j, 0 ≤ A i j ∧ A i j ≤ C i j) ∧
      (∀ i, ∑ j, A i j = r i) ∧
      (∀ j, ∑ i, A i j = c j))
    ↔
    (∀ (S : Finset I) (T : Finset J),
      ∑ i ∈ S, r i - ∑ j ∈ T, c j ≤ ∑ i ∈ S, ∑ j ∈ Tᶜ, C i j) := by
  constructor
  · rintro ⟨A, hA_bounds, hr, hc⟩ S T
    have hS : ∑ i ∈ S, r i = ∑ i ∈ S, ∑ j : J, A i j :=
      Finset.sum_congr rfl fun i _ => (hr i).symm
    have hT : ∑ j ∈ T, c j = ∑ j ∈ T, ∑ i : I, A i j :=
      Finset.sum_congr rfl fun j _ => (hc j).symm
    rw [hS, hT]
    have hsplit1 : ∑ i ∈ S, ∑ j : J, A i j =
        (∑ i ∈ S, ∑ j ∈ T, A i j) + (∑ i ∈ S, ∑ j ∈ Tᶜ, A i j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (Finset.sum_add_sum_compl T (fun j => A i j)).symm
    have hsplit2 : ∑ j ∈ T, ∑ i : I, A i j =
        (∑ j ∈ T, ∑ i ∈ S, A i j) + (∑ j ∈ T, ∑ i ∈ Sᶜ, A i j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (Finset.sum_add_sum_compl S (fun i => A i j)).symm
    rw [hsplit1, hsplit2, Finset.sum_comm (s := T) (t := S)]
    have hnonneg : 0 ≤ ∑ j ∈ T, ∑ i ∈ Sᶜ, A i j :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => (hA_bounds i j).1
    have hle : ∑ i ∈ S, ∑ j ∈ Tᶜ, A i j ≤ ∑ i ∈ S, ∑ j ∈ Tᶜ, C i j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hA_bounds i j).2
    linarith
  · intro hcuts
    by_contra hno
    let B : Set (I → J → ℝ) :=
      { A | ∀ i j, 0 ≤ A i j ∧ A i j ≤ C i j }
    let Φ : (I → J → ℝ) →L[ℝ] (I → ℝ) × (J → ℝ) :=
      { toFun := fun A => (fun i => ∑ j, A i j, fun j => ∑ i, A i j)
        map_add' := fun A₁ A₂ => by ext <;> simp [Finset.sum_add_distrib]
        map_smul' := fun s A => by ext <;> simp [Finset.mul_sum]
        cont := Continuous.prodMk
          (continuous_pi fun i => continuous_finsetSum _ fun j _ =>
            (continuous_apply j).comp (continuous_apply i))
          (continuous_pi fun j => continuous_finsetSum _ fun i _ =>
            (continuous_apply j).comp (continuous_apply i)) }
    let K : Set ((I → ℝ) × (J → ℝ)) := Φ '' B
    have hB_eq : B = Set.univ.pi (fun i => Set.univ.pi (fun j => Set.Icc (0 : ℝ) (C i j))) := by
      ext A
      simp only [B, Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Icc]
    have hB_compact : IsCompact B := by
      rw [hB_eq]
      exact isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_Icc
    have hB_convex : Convex ℝ B := by
      rw [hB_eq]
      exact convex_pi fun i _ => convex_pi fun j _ => convex_Icc _ _
    have hK_compact : IsCompact K := hB_compact.image Φ.continuous
    have hK_closed : IsClosed K := hK_compact.isClosed
    have hK_convex : Convex ℝ K := hB_convex.linear_image Φ.toLinearMap
    have hrc_not : (r, c) ∉ K := by
      rintro ⟨A, hA, hEq⟩
      apply hno
      refine ⟨A, hA, ?_, ?_⟩
      · intro i; exact congrArg (fun p => p.1 i) hEq
      · intro j; exact congrArg (fun p => p.2 j) hEq
    obtain ⟨f, s, hfK, hfrc⟩ := geometric_hahn_banach_closed_point hK_convex hK_closed hrc_not
    let u : I → ℝ := fun i => f (Pi.single i 1, 0)
    let v : J → ℝ := fun j => f (0, Pi.single j 1)
    have hf_eval : ∀ (x : I → ℝ) (y : J → ℝ),
        f (x, y) = ∑ i, u i * x i + ∑ j, v j * y j := by
      intro x y
      have hdecomp : (x, y) = (∑ i, x i • (Pi.single i (1 : ℝ), (0 : J → ℝ))) +
          (∑ j, y j • ((0 : I → ℝ), Pi.single j (1 : ℝ))) := by
        ext i_or_j
        · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply, mul_zero,
            Finset.sum_const_zero, add_zero, mul_ite, mul_one, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
        · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply, mul_zero,
            Finset.sum_const_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
      conv_lhs => rw [hdecomp, map_add, map_sum, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
    let A_opt : I → J → ℝ := fun i j => if 0 < u i + v j then C i j else 0
    have hA_opt_mem : A_opt ∈ B := by
      intro i j
      by_cases hpos : 0 < u i + v j
      · simp [A_opt, hpos, hC i j]
      · simp [A_opt, hpos, hC i j]
    have hf_opt_lt : f (Φ A_opt) < f (r, c) := lt_trans (hfK _ ⟨A_opt, hA_opt_mem, rfl⟩) hfrc
    have hopt_val : f (Φ A_opt) = ∑ i, ∑ j, max (u i + v j) 0 * C i j := by
      rw [hf_eval]
      simp only [Φ, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : ∑ i : I, u i * (∑ j : J, A_opt i j) = ∑ i : I, ∑ j : J, u i * A_opt i j :=
        Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      have h2 : ∑ j : J, v j * (∑ i : I, A_opt i j) = ∑ i : I, ∑ j : J, v j * A_opt i j := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hpos : 0 < u i + v j
      · simp only [A_opt, hpos, ↓reduceIte, max_eq_left hpos.le]
        ring
      · simp only [A_opt, hpos, ↓reduceIte, mul_zero, add_zero, max_eq_right (not_lt.1 hpos), zero_mul]
    rw [hopt_val, hf_eval] at hf_opt_lt
    let Pts : Finset ℝ := Finset.image u Finset.univ ∪ Finset.image (fun j => -v j) Finset.univ
    by_cases hPts : Pts.Nonempty
    · let L := Pts.sort (· ≤ ·)
      have hL_sorted : L.Pairwise (· ≤ ·) := Pts.pairwise_sort (· ≤ ·)
      have hL_ne : L ≠ [] := by
        intro hemp
        rcases hPts with ⟨x, hx⟩
        have hxL : x ∈ L := (Pts.mem_sort (· ≤ ·)).2 hx
        rw [hemp] at hxL
        exact List.not_mem_nil hxL
      cases hL_eq : L with
      | nil => exact absurd hL_eq hL_ne
      | cons t₀ ts =>
        rw [hL_eq] at hL_sorted
        have hu_mem : ∀ i : I, u i ∈ t₀ :: ts := fun i => by
          rw [← hL_eq]
          exact (Pts.mem_sort (· ≤ ·)).2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        have hv_mem : ∀ j : J, -v j ∈ t₀ :: ts := fun j => by
          rw [← hL_eq]
          exact (Pts.mem_sort (· ≤ ·)).2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
        have hu_rep : ∀ i : I, u i = t₀ + ((adjPairs (t₀ :: ts)).map fun p => if p.1 < u i then p.2 - p.1 else 0).sum :=
          fun i => (sum_adjPairs_lt hL_sorted (hu_mem i)).symm
        have hv_rep : ∀ j : J, v j = -t₀ - ((adjPairs (t₀ :: ts)).map fun p => if p.1 < -v j then p.2 - p.1 else 0).sum := by
          intro j
          have h := sum_adjPairs_lt hL_sorted (hv_mem j)
          linarith
        have hmax_rep : ∀ i j, max (u i + v j) 0 =
            ((adjPairs (t₀ :: ts)).map fun p => if p.1 < u i ∧ ¬ p.1 < -v j then p.2 - p.1 else 0).sum := by
          intro i j
          have h := (sum_adjPairs_max hL_sorted (hu_mem i) (hv_mem j)).symm
          simpa [sub_neg_eq_add] using h
        have hu_sum : ∑ i : I, u i * r i = t₀ * ∑ i : I, r i +
            ((adjPairs (t₀ :: ts)).map fun p => (p.2 - p.1) *
              ∑ i ∈ Finset.univ.filter (fun i => p.1 < u i), r i).sum := by
          conv_lhs =>
            arg 2; ext i; rw [hu_rep i, add_mul]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          induction adjPairs (t₀ :: ts) with
          | nil => simp
          | cons p ps ih =>
            simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
            rw [← ih]
            congr 1
            rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> ring
        have hv_sum : ∑ j : J, v j * c j = -t₀ * ∑ j : J, c j -
            ((adjPairs (t₀ :: ts)).map fun p => (p.2 - p.1) *
              ∑ j ∈ Finset.univ.filter (fun j => p.1 < -v j), c j).sum := by
          conv_lhs =>
            arg 2; ext j; rw [hv_rep j, sub_mul]
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          congr 1
          induction adjPairs (t₀ :: ts) with
          | nil => simp
          | cons p ps ih =>
            simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
            rw [← ih]
            congr 1
            rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
        have h_lhs : ∑ i : I, u i * r i + ∑ j : J, v j * c j =
            ((adjPairs (t₀ :: ts)).map fun p => (p.2 - p.1) *
              ((∑ i ∈ Finset.univ.filter (fun i => p.1 < u i), r i) -
               (∑ j ∈ Finset.univ.filter (fun j => p.1 < -v j), c j))).sum := by
          rw [hu_sum, hv_sum, hsum]
          have hsub := list_map_sub_sum (adjPairs (t₀ :: ts))
            (fun p => (p.2 - p.1) * ∑ i ∈ Finset.univ.filter (fun i => p.1 < u i), r i)
            (fun p => (p.2 - p.1) * ∑ j ∈ Finset.univ.filter (fun j => p.1 < -v j), c j)
          have hmul : (List.map (fun p =>
                (p.2 - p.1) * ∑ i ∈ Finset.univ.filter (fun i => p.1 < u i), r i -
                (p.2 - p.1) * ∑ j ∈ Finset.univ.filter (fun j => p.1 < -v j), c j) (adjPairs (t₀ :: ts))).sum =
              (List.map (fun p => (p.2 - p.1) *
                ((∑ i ∈ Finset.univ.filter (fun i => p.1 < u i), r i) -
                 (∑ j ∈ Finset.univ.filter (fun j => p.1 < -v j), c j))) (adjPairs (t₀ :: ts))).sum := by
            congr 1
            exact List.map_congr_left fun p _ => by ring
          linarith
        have h_rhs : ∑ i : I, ∑ j : J, max (u i + v j) 0 * C i j =
            ((adjPairs (t₀ :: ts)).map fun p => (p.2 - p.1) *
              ∑ i ∈ Finset.univ.filter (fun i => p.1 < u i),
                ∑ j ∈ (Finset.univ.filter (fun j => p.1 < -v j))ᶜ, C i j).sum := by
          conv_lhs =>
            arg 2; ext i; arg 2; ext j; rw [hmax_rep i j]
          induction adjPairs (t₀ :: ts) with
          | nil => simp
          | cons p ps ih =>
            simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
            rw [← ih]
            congr 1
            rw [Finset.mul_sum]
            have hfilter : ∀ i : I,
                ∑ j : J, (if p.1 < u i ∧ ¬ p.1 < -v j then p.2 - p.1 else 0) * C i j =
                ∑ j ∈ (Finset.univ.filter (fun j => p.1 < -v j))ᶜ,
                  if p.1 < u i then (p.2 - p.1) * C i j else 0 := by
              intro i
              rw [Finset.compl_filter, Finset.sum_filter]
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases h1 : p.1 < u i <;> by_cases h2 : p.1 < -v j <;> simp [h1, h2]
            simp_rw [hfilter, ← Finset.sum_filter]
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases h1 : p.1 < u i
            · simp [h1, Finset.mul_sum]
            · simp [h1]
        have hdiff_le : (∑ i : I, u i * r i + ∑ j : J, v j * c j) -
            ∑ i : I, ∑ j : J, max (u i + v j) 0 * C i j ≤ 0 := by
          rw [h_lhs, h_rhs, list_map_sub_sum]
          refine list_sum_nonpos _ fun x hx => ?_
          simp only [List.mem_map] at hx
          rcases hx with ⟨p, hp, rfl⟩
          have hple : 0 ≤ p.2 - p.1 := sub_nonneg.2 (adjPairs_le hL_sorted p hp)
          have hcut := hcuts (Finset.univ.filter (fun i => p.1 < u i))
            (Finset.univ.filter (fun j => p.1 < -v j))
          have hnonpos : (p.2 - p.1) *
              ((∑ i ∈ Finset.univ.filter (fun i => p.1 < u i), r i -
                ∑ j ∈ Finset.univ.filter (fun j => p.1 < -v j), c j) -
               ∑ i ∈ Finset.univ.filter (fun i => p.1 < u i),
                ∑ j ∈ (Finset.univ.filter (fun j => p.1 < -v j))ᶜ, C i j) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hple (sub_nonpos.2 hcut)
          linarith
        linarith
    · have hI : IsEmpty I := ⟨fun i => hPts ⟨u i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩⟩
      have hJ : IsEmpty J := ⟨fun j => hPts ⟨-v j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩⟩
      simp at hf_opt_lt

end BipartiteTransport

/-!
## Binary treatment

From here on `X` is `Bool`. A response type for `Z` is then a pair `(Z(0), Z(1))`, built by
`mkRespZ z₀ z₁`, and similarly for `Y`. The cut inequalities are indexed by pairs `(E₀, E₁)`
of finite sets of `(y, z)` cells.
-/

section BinaryUC

variable {ValY ValZ : Type} [Fintype ValY] [Fintype ValZ]
  [DecidableEq ValY] [DecidableEq ValZ]

/-- The `Z`-response type with `Z(0) = z₀` and `Z(1) = z₁`. -/
def mkRespZ (z₀ z₁ : ValZ) : RespZ Bool ValZ := fun b => if b then z₁ else z₀

/-- The `Y`-response type with `Y(0) = y₀` and `Y(1) = y₁`. -/
def mkRespY (y₀ y₁ : ValY) : RespY Bool ValY := fun b => if b then y₁ else y₀

/-- A `Z`-response type for binary `X` is the same as the pair `(Z(0), Z(1))`. -/
def respZEquiv : RespZ Bool ValZ ≃ ValZ × ValZ where
  toFun r := (r false, r true)
  invFun p := mkRespZ p.1 p.2
  left_inv r := by funext b; cases b <;> rfl
  right_inv p := by cases p; rfl

/-- A `Y`-response type for binary `X` is the same as the pair `(Y(0), Y(1))`. -/
def respYEquiv : RespY Bool ValY ≃ ValY × ValY where
  toFun r := (r false, r true)
  invFun p := mkRespY p.1 p.2
  left_inv r := by funext b; cases b <;> rfl
  right_inv p := by cases p; rfl

omit [Fintype ValY] [Fintype ValZ] [DecidableEq ValY] [DecidableEq ValZ] in
@[simp] lemma mkRespZ_false (z₀ z₁ : ValZ) : mkRespZ z₀ z₁ false = z₀ := rfl
omit [Fintype ValY] [Fintype ValZ] [DecidableEq ValY] [DecidableEq ValZ] in
@[simp] lemma mkRespZ_true (z₀ z₁ : ValZ) : mkRespZ z₀ z₁ true = z₁ := rfl
omit [Fintype ValY] [Fintype ValZ] [DecidableEq ValY] [DecidableEq ValZ] in
@[simp] lemma mkRespY_false (y₀ y₁ : ValY) : mkRespY y₀ y₁ false = y₀ := rfl
omit [Fintype ValY] [Fintype ValZ] [DecidableEq ValY] [DecidableEq ValZ] in
@[simp] lemma mkRespY_true (y₀ y₁ : ValY) : mkRespY y₀ y₁ true = y₁ := rfl

omit [DecidableEq ValY] [DecidableEq ValZ] in
private lemma sum_resp_pair (F : (ValY × ValZ) → (ValY × ValZ) → ℝ) :
    (∑ rZ : RespZ Bool ValZ, ∑ rY : RespY Bool ValY,
      F (rY false, rZ false) (rY true, rZ true)) =
    ∑ yz₀ : ValY × ValZ, ∑ yz₁ : ValY × ValZ, F yz₀ yz₁ := by
  rw [← Equiv.sum_comp respZEquiv.symm]
  simp_rw [← Equiv.sum_comp respYEquiv.symm]
  simp only [respZEquiv, respYEquiv, Equiv.coe_fn_symm_mk, mkRespZ_false, mkRespZ_true,
    mkRespY_false, mkRespY_true]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  -- Currently: ∑ z₀, ∑ z₁, ∑ y₀, ∑ y₁, ...
  -- Step 1: swap z₁ and y₀ -> ∑ z₀, ∑ y₀, ∑ z₁, ∑ y₁
  have h1 : ∀ z₀ : ValZ,
      (∑ z₁ : ValZ, ∑ y₀ : ValY, ∑ y₁ : ValY, F (y₀, z₀) (y₁, z₁)) =
      ∑ y₀ : ValY, ∑ z₁ : ValZ, ∑ y₁ : ValY, F (y₀, z₀) (y₁, z₁) :=
    fun _ => Finset.sum_comm
  simp_rw [h1]
  -- Step 2: swap z₀ and y₀ -> ∑ y₀, ∑ z₀, ∑ z₁, ∑ y₁
  rw [Finset.sum_comm]
  -- Step 3: swap z₁ and y₁ -> ∑ y₀, ∑ z₀, ∑ y₁, ∑ z₁
  have h2 : ∀ (y₀ : ValY) (z₀ : ValZ),
      (∑ z₁ : ValZ, ∑ y₁ : ValY, F (y₀, z₀) (y₁, z₁)) =
      ∑ y₁ : ValY, ∑ z₁ : ValZ, F (y₀, z₀) (y₁, z₁) :=
    fun _ _ => Finset.sum_comm
  simp_rw [h2]

/-- **The pouring problem for fixed response-type distributions.** For binary `X` and fixed
distributions `α`, `β`, there are conditional distributions `q` with `p = ucForward α β q` if
and only if, for every pair `(E₀, E₁)`, the piles trapped in `E₀` (at `X = 0`) and `E₁`
(at `X = 1`) weigh no more than `p` puts there. -/
theorem binary_transport_iff_cuts (p : Bool × ValY × ValZ → ℝ)
    (hp : p ∈ stdSimplex ℝ (Bool × ValY × ValZ))
    (α : RespZ Bool ValZ → ℝ) (hα : α ∈ stdSimplex ℝ (RespZ Bool ValZ))
    (β : RespY Bool ValY → ℝ) (hβ : β ∈ stdSimplex ℝ (RespY Bool ValY)) :
    (∃ q : RespZ Bool ValZ × RespY Bool ValY → Bool → ℝ,
      (∀ r, q r ∈ stdSimplex ℝ Bool) ∧ p = ucForward α β q) ↔
    ∀ (E₀ E₁ : Finset (ValY × ValZ)),
      ∑ yz₀ ∈ E₀, ∑ yz₁ ∈ E₁, α (mkRespZ yz₀.2 yz₁.2) * β (mkRespY yz₀.1 yz₁.1) ≤
        ∑ yz ∈ E₀, p (false, yz.1, yz.2) + ∑ yz ∈ E₁, p (true, yz.1, yz.2) := by
  constructor
  · rintro ⟨q, hq, rfl⟩ E₀ E₁
    have hL :
        (∑ yz₀ ∈ E₀, ∑ yz₁ ∈ E₁, α (mkRespZ yz₀.2 yz₁.2) * β (mkRespY yz₀.1 yz₁.1)) =
        ∑ rZ : RespZ Bool ValZ, ∑ rY : RespY Bool ValY,
          if (rY false, rZ false) ∈ E₀ ∧ (rY true, rZ true) ∈ E₁
          then α rZ * β rY else 0 := by
      have heq1 : (∑ yz₀ ∈ E₀, ∑ yz₁ ∈ E₁, α (mkRespZ yz₀.2 yz₁.2) * β (mkRespY yz₀.1 yz₁.1)) =
          ∑ yz₀ : ValY × ValZ, ∑ yz₁ : ValY × ValZ,
            if yz₀ ∈ E₀ ∧ yz₁ ∈ E₁ then α (mkRespZ yz₀.2 yz₁.2) * β (mkRespY yz₀.1 yz₁.1) else 0 := by
        have hstep : ∀ yz₀ : ValY × ValZ,
            (if yz₀ ∈ E₀ then ∑ yz₁ ∈ E₁, α (mkRespZ yz₀.2 yz₁.2) * β (mkRespY yz₀.1 yz₁.1) else 0) =
            ∑ yz₁ : ValY × ValZ,
              if yz₀ ∈ E₀ ∧ yz₁ ∈ E₁ then α (mkRespZ yz₀.2 yz₁.2) * β (mkRespY yz₀.1 yz₁.1) else 0 := by
          intro yz₀
          by_cases h0 : yz₀ ∈ E₀
          · simp only [h0, true_and, ↓reduceIte]
            symm
            rw [Finset.sum_ite_mem Finset.univ E₁, Finset.univ_inter]
          · simp only [h0, false_and, ↓reduceIte, Finset.sum_const_zero]
        simp_rw [← hstep]
        symm
        rw [Finset.sum_ite_mem Finset.univ E₀, Finset.univ_inter]
      rw [heq1, ← sum_resp_pair (fun yz₀ yz₁ =>
        if yz₀ ∈ E₀ ∧ yz₁ ∈ E₁ then α (mkRespZ yz₀.2 yz₁.2) * β (mkRespY yz₀.1 yz₁.1) else 0)]
      refine Finset.sum_congr rfl fun rZ _ => Finset.sum_congr rfl fun rY _ => ?_
      have hz : mkRespZ (rZ false) (rZ true) = rZ := by funext b; cases b <;> rfl
      have hy : mkRespY (rY false) (rY true) = rY := by funext b; cases b <;> rfl
      rw [hz, hy]
    have hR0 :
        (∑ yz ∈ E₀, ucForward α β q (false, yz.1, yz.2)) =
        ∑ rZ : RespZ Bool ValZ, ∑ rY : RespY Bool ValY,
          if (rY false, rZ false) ∈ E₀ then α rZ * β rY * q (rZ, rY) false else 0 := by
      simp only [ucForward]
      rw [Finset.sum_comm]
      have hsw :
          (∑ rZ : RespZ Bool ValZ, ∑ yz ∈ E₀, ∑ rY : RespY Bool ValY,
            if rZ false = yz.2 ∧ rY false = yz.1
            then α rZ * β rY * q (rZ, rY) false else 0) =
          ∑ rZ : RespZ Bool ValZ, ∑ rY : RespY Bool ValY, ∑ yz ∈ E₀,
            if rZ false = yz.2 ∧ rY false = yz.1
            then α rZ * β rY * q (rZ, rY) false else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hsw]
      refine Finset.sum_congr rfl fun rZ _ => Finset.sum_congr rfl fun rY _ => ?_
      by_cases hmem : (rY false, rZ false) ∈ E₀
      · rw [if_pos hmem, Finset.sum_eq_single (rY false, rZ false)]
        · simp
        · intro yz _ hne
          rw [if_neg]
          rintro ⟨h1, h2⟩
          exact hne (Prod.ext h2.symm h1.symm)
        · intro hnot; exact absurd hmem hnot
      · rw [if_neg hmem, Finset.sum_eq_zero]
        intro yz hyz
        rw [if_neg]
        rintro ⟨h1, h2⟩
        apply hmem
        convert hyz using 1
        exact Prod.ext h2 h1
    have hR1 :
        (∑ yz ∈ E₁, ucForward α β q (true, yz.1, yz.2)) =
        ∑ rZ : RespZ Bool ValZ, ∑ rY : RespY Bool ValY,
          if (rY true, rZ true) ∈ E₁ then α rZ * β rY * q (rZ, rY) true else 0 := by
      simp only [ucForward]
      rw [Finset.sum_comm]
      have hsw :
          (∑ rZ : RespZ Bool ValZ, ∑ yz ∈ E₁, ∑ rY : RespY Bool ValY,
            if rZ true = yz.2 ∧ rY true = yz.1
            then α rZ * β rY * q (rZ, rY) true else 0) =
          ∑ rZ : RespZ Bool ValZ, ∑ rY : RespY Bool ValY, ∑ yz ∈ E₁,
            if rZ true = yz.2 ∧ rY true = yz.1
            then α rZ * β rY * q (rZ, rY) true else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hsw]
      refine Finset.sum_congr rfl fun rZ _ => Finset.sum_congr rfl fun rY _ => ?_
      by_cases hmem : (rY true, rZ true) ∈ E₁
      · rw [if_pos hmem, Finset.sum_eq_single (rY true, rZ true)]
        · simp
        · intro yz _ hne
          rw [if_neg]
          rintro ⟨h1, h2⟩
          exact hne (Prod.ext h2.symm h1.symm)
        · intro hnot; exact absurd hmem hnot
      · rw [if_neg hmem, Finset.sum_eq_zero]
        intro yz hyz
        rw [if_neg]
        rintro ⟨h1, h2⟩
        apply hmem
        convert hyz using 1
        exact Prod.ext h2 h1
    rw [hL, hR0, hR1, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun rZ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun rY _ => ?_
    have hqsum : q (rZ, rY) false + q (rZ, rY) true = 1 := by
      have := (hq (rZ, rY)).2
      simpa [Fintype.sum_bool, add_comm] using this
    have hq0 : 0 ≤ q (rZ, rY) false := (hq (rZ, rY)).1 false
    have hq1 : 0 ≤ q (rZ, rY) true := (hq (rZ, rY)).1 true
    have hαβ : 0 ≤ α rZ * β rY := mul_nonneg (hα.1 rZ) (hβ.1 rY)
    by_cases h0 : (rY false, rZ false) ∈ E₀ <;> by_cases h1 : (rY true, rZ true) ∈ E₁
    · simp only [h0, h1, and_self, ↓reduceIte]
      nlinarith
    · simp only [h0, h1, and_false, ↓reduceIte, add_zero]
      exact mul_nonneg hαβ hq0
    · simp only [h0, h1, false_and, ↓reduceIte, zero_add]
      exact mul_nonneg hαβ hq1
    · simp only [h0, h1, and_self, ↓reduceIte, add_zero, le_refl]
  · intro hcuts
    let C : (ValY × ValZ) → (ValY × ValZ) → ℝ :=
      fun yz₀ yz₁ => α (mkRespZ yz₀.2 yz₁.2) * β (mkRespY yz₀.1 yz₁.1)
    have hC : ∀ i j, 0 ≤ C i j := fun i j => mul_nonneg (hα.1 _) (hβ.1 _)
    have hC_sum : ∑ i : ValY × ValZ, ∑ j : ValY × ValZ, C i j = 1 := by
      have hre : (∑ i : ValY × ValZ, ∑ j : ValY × ValZ, C i j) =
          ∑ rZ : RespZ Bool ValZ, ∑ rY : RespY Bool ValY, α rZ * β rY := by
        rw [← sum_resp_pair C]
        refine Finset.sum_congr rfl fun rZ _ => Finset.sum_congr rfl fun rY _ => ?_
        have hz : mkRespZ (rZ false) (rZ true) = rZ := by funext b; cases b <;> rfl
        have hy : mkRespY (rY false) (rY true) = rY := by funext b; cases b <;> rfl
        simp [C, hz, hy]
      rw [hre, ← Finset.sum_mul_sum, hα.2, hβ.2, one_mul]
    let r : (ValY × ValZ) → ℝ := fun yz₀ => p (false, yz₀.1, yz₀.2)
    let c : (ValY × ValZ) → ℝ := fun yz₁ => (∑ yz₀ : ValY × ValZ, C yz₀ yz₁) - p (true, yz₁.1, yz₁.2)
    have hp_sum : (∑ yz₀ : ValY × ValZ, p (false, yz₀.1, yz₀.2)) +
        (∑ yz₁ : ValY × ValZ, p (true, yz₁.1, yz₁.2)) = 1 := by
      have hp2 := hp.2
      rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm] at hp2
      exact hp2
    have hrc_sum : ∑ i : ValY × ValZ, r i = ∑ j : ValY × ValZ, c j := by
      simp only [r, c, Finset.sum_sub_distrib]
      rw [Finset.sum_comm, hC_sum]
      linarith
    have htrans_cuts : ∀ (S T : Finset (ValY × ValZ)),
        ∑ i ∈ S, r i - ∑ j ∈ T, c j ≤ ∑ i ∈ S, ∑ j ∈ Tᶜ, C i j := by
      intro S T
      have hc_sub : ∑ j ∈ T, c j =
          (∑ j ∈ T, ∑ i : ValY × ValZ, C i j) - ∑ j ∈ T, p (true, j.1, j.2) := by
        simp [c, Finset.sum_sub_distrib]
      have h_all : (∑ i ∈ S, ∑ j ∈ Tᶜ, C i j) + (∑ j ∈ T, ∑ i : ValY × ValZ, C i j) =
          1 - ∑ i ∈ Sᶜ, ∑ j ∈ Tᶜ, C i j := by
        have hS1 : (∑ i ∈ S, ∑ j ∈ Tᶜ, C i j) + (∑ i ∈ Sᶜ, ∑ j ∈ Tᶜ, C i j) =
            ∑ i : ValY × ValZ, ∑ j ∈ Tᶜ, C i j :=
          Finset.sum_add_sum_compl S _
        have hT1 : (∑ j ∈ T, ∑ i : ValY × ValZ, C i j) +
            (∑ j ∈ Tᶜ, ∑ i : ValY × ValZ, C i j) =
            ∑ j : ValY × ValZ, ∑ i : ValY × ValZ, C i j :=
          Finset.sum_add_sum_compl T _
        rw [Finset.sum_comm (s := Finset.univ) (t := Tᶜ)] at hS1
        rw [Finset.sum_comm] at hC_sum
        linarith
      have hcut_compl := hcuts Sᶜ Tᶜ
      have hp0_split : ∑ i ∈ S, r i + ∑ i ∈ Sᶜ, p (false, i.1, i.2) =
          ∑ i : ValY × ValZ, p (false, i.1, i.2) :=
        Finset.sum_add_sum_compl S (fun i => p (false, i.1, i.2))
      have hp1_split : ∑ j ∈ T, p (true, j.1, j.2) + ∑ j ∈ Tᶜ, p (true, j.1, j.2) =
          ∑ j : ValY × ValZ, p (true, j.1, j.2) :=
        Finset.sum_add_sum_compl T (fun j => p (true, j.1, j.2))
      linarith
    obtain ⟨A, hA_bounds, hA_row, hA_col⟩ :=
      (transport_exists_iff_cuts C hC r c hrc_sum).2 htrans_cuts
    let q : RespZ Bool ValZ × RespY Bool ValY → Bool → ℝ := fun rZ_rY b =>
      if α rZ_rY.1 * β rZ_rY.2 = 0 then uniformDist Bool b
      else
        let a := A (rZ_rY.2 false, rZ_rY.1 false) (rZ_rY.2 true, rZ_rY.1 true) /
          (α rZ_rY.1 * β rZ_rY.2)
        if b then 1 - a else a
    have hq_mem : ∀ rZ_rY, q rZ_rY ∈ stdSimplex ℝ Bool := by
      rintro ⟨rZ, rY⟩
      by_cases h0 : α rZ * β rY = 0
      · simp only [q, h0, ↓reduceIte]
        exact uniformDist_mem_stdSimplex Bool
      · have hpos : 0 < α rZ * β rY :=
          lt_of_le_of_ne (mul_nonneg (hα.1 rZ) (hβ.1 rY)) (Ne.symm h0)
        have hC_eq : C (rY false, rZ false) (rY true, rZ true) = α rZ * β rY := by
          simp only [C]
          have hz : mkRespZ (rZ false) (rZ true) = rZ := by funext b; cases b <;> rfl
          have hy : mkRespY (rY false) (rY true) = rY := by funext b; cases b <;> rfl
          rw [hz, hy]
        have ha_bounds := hA_bounds (rY false, rZ false) (rY true, rZ true)
        rw [hC_eq] at ha_bounds
        have ha0 : 0 ≤ A (rY false, rZ false) (rY true, rZ true) / (α rZ * β rY) :=
          div_nonneg ha_bounds.1 hpos.le
        have ha1 : A (rY false, rZ false) (rY true, rZ true) / (α rZ * β rY) ≤ 1 :=
          (div_le_one hpos).2 ha_bounds.2
        refine ⟨fun b => ?_, ?_⟩
        · cases b <;> simp only [q, h0, ↓reduceIte, Bool.false_eq_true]
          · exact ha0
          · exact sub_nonneg.2 ha1
        · rw [Fintype.sum_bool]
          simp only [q, h0, ↓reduceIte]
          simp only [ite_false, Bool.false_eq_true]
          ring
    refine ⟨q, hq_mem, funext fun ⟨x, y, z⟩ => ?_⟩
    cases x
    · -- x = false
      simp only [ucForward]
      have hre :
          (∑ rZ : RespZ Bool ValZ, ∑ rY : RespY Bool ValY,
            if rZ false = z ∧ rY false = y then α rZ * β rY * q (rZ, rY) false else 0) =
          ∑ yz₀ : ValY × ValZ, ∑ yz₁ : ValY × ValZ,
            if yz₀.2 = z ∧ yz₀.1 = y then A yz₀ yz₁ else 0 := by
        rw [← sum_resp_pair (fun yz₀ yz₁ => if yz₀.2 = z ∧ yz₀.1 = y then A yz₀ yz₁ else 0)]
        refine Finset.sum_congr rfl fun rZ _ => Finset.sum_congr rfl fun rY _ => ?_
        by_cases hcond : rZ false = z ∧ rY false = y
        · rcases hcond with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          by_cases h0 : α rZ * β rY = 0
          · have ha_b := hA_bounds (rY false, rZ false) (rY true, rZ true)
            have hC0 : C (rY false, rZ false) (rY true, rZ true) = 0 := by
              have hz : mkRespZ (rZ false) (rZ true) = rZ := by funext b; cases b <;> rfl
              have hy : mkRespY (rY false) (rY true) = rY := by funext b; cases b <;> rfl
              simp [C, hz, hy, h0]
            have hA0 : A (rY false, rZ false) (rY true, rZ true) = 0 :=
              le_antisymm (ha_b.2.trans hC0.le) ha_b.1
            rw [h0, zero_mul, hA0]
          · simp only [q, h0, ↓reduceIte, Bool.false_eq_true]
            rw [mul_div_cancel₀ _ h0]
        · simp only [hcond, ↓reduceIte]
      rw [hre]
      have hsum_A :
          (∑ yz₀ : ValY × ValZ, ∑ yz₁ : ValY × ValZ,
            if yz₀.2 = z ∧ yz₀.1 = y then A yz₀ yz₁ else 0) =
          ∑ yz₁ : ValY × ValZ, A (y, z) yz₁ := by
        rw [Finset.sum_eq_single (y, z)]
        · simp
        · intro yz₀ _ hne
          rw [Finset.sum_eq_zero]
          intro yz₁ _
          rw [if_neg]
          rintro ⟨h1, h2⟩
          exact hne (Prod.ext h2 h1)
        · intro hnot; exact absurd (Finset.mem_univ (y, z)) hnot
      rw [hsum_A, hA_row (y, z)]
    · -- x = true
      simp only [ucForward]
      have hre :
          (∑ rZ : RespZ Bool ValZ, ∑ rY : RespY Bool ValY,
            if rZ true = z ∧ rY true = y then α rZ * β rY * q (rZ, rY) true else 0) =
          ∑ yz₀ : ValY × ValZ, ∑ yz₁ : ValY × ValZ,
            if yz₁.2 = z ∧ yz₁.1 = y then C yz₀ yz₁ - A yz₀ yz₁ else 0 := by
        rw [← sum_resp_pair (fun yz₀ yz₁ => if yz₁.2 = z ∧ yz₁.1 = y then C yz₀ yz₁ - A yz₀ yz₁ else 0)]
        refine Finset.sum_congr rfl fun rZ _ => Finset.sum_congr rfl fun rY _ => ?_
        have hC_eq : C (rY false, rZ false) (rY true, rZ true) = α rZ * β rY := by
          have hz : mkRespZ (rZ false) (rZ true) = rZ := by funext b; cases b <;> rfl
          have hy : mkRespY (rY false) (rY true) = rY := by funext b; cases b <;> rfl
          simp [C, hz, hy]
        by_cases hcond : rZ true = z ∧ rY true = y
        · rcases hcond with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          by_cases h0 : α rZ * β rY = 0
          · have ha_b := hA_bounds (rY false, rZ false) (rY true, rZ true)
            have hC0 : C (rY false, rZ false) (rY true, rZ true) = 0 := by rw [hC_eq, h0]
            have hA0 : A (rY false, rZ false) (rY true, rZ true) = 0 :=
              le_antisymm (ha_b.2.trans hC0.le) ha_b.1
            rw [h0, zero_mul, hC0, hA0, sub_zero]
          · simp only [q, h0, ↓reduceIte]
            rw [mul_sub, mul_one, mul_div_cancel₀ _ h0, hC_eq]
        · simp only [hcond, ↓reduceIte]
      rw [hre, Finset.sum_comm]
      have hsum_B :
          (∑ yz₁ : ValY × ValZ, ∑ yz₀ : ValY × ValZ,
            if yz₁.2 = z ∧ yz₁.1 = y then C yz₀ yz₁ - A yz₀ yz₁ else 0) =
          ∑ yz₀ : ValY × ValZ, (C yz₀ (y, z) - A yz₀ (y, z)) := by
        rw [Finset.sum_eq_single (y, z)]
        · simp
        · intro yz₁ _ hne
          rw [Finset.sum_eq_zero]
          intro yz₀ _
          rw [if_neg]
          rintro ⟨h1, h2⟩
          exact hne (Prod.ext h2 h1)
        · intro hnot; exact absurd (Finset.mem_univ (y, z)) hnot
      rw [hsum_B, Finset.sum_sub_distrib, hA_col (y, z)]
      simp only [c]
      ring

/-- **The cut characterization.** For binary `X` and any finite `Y`, `Z`, a distribution
`p` is in the UC model if and only if there are distributions `α` of `Z`-response types and
`β` of `Y`-response types satisfying every cut inequality: for all sets `E₀`, `E₁` of
`(y, z)` cells, the mass of the pairs of response types whose `X = 0` cell is in `E₀` and
whose `X = 1` cell is in `E₁` is at most `p(E₀ at X = 0) + p(E₁ at X = 1)`.

This is the same statement as Theorem 2 of Sihag, Patra and Pan (2026,
arXiv:2612.00261): their classicality criterion is the existence of response-type
distributions `α`, `β` satisfying the supply–demand (Gale) inequalities, and for binary
variables their supply–demand system on `K₄,₄` is exactly the `256` cuts below, cell for cell. Their proof
is a paper argument for finite partitions; here the statement is proved in Lean, on top of
the general reduction `inUCModel_iff_inUCBilinear` (`BilinearReduction.lean`), which
applies to arbitrary finite observed alphabets. -/
theorem binary_UC_iff_cuts (p : Bool × ValY × ValZ → ℝ)
    (hp : p ∈ stdSimplex ℝ (Bool × ValY × ValZ)) :
    InUCModel p ↔
      ∃ α ∈ stdSimplex ℝ (RespZ Bool ValZ),
      ∃ β ∈ stdSimplex ℝ (RespY Bool ValY),
      ∀ (E₀ E₁ : Finset (ValY × ValZ)),
        ∑ yz₀ ∈ E₀, ∑ yz₁ ∈ E₁, α (mkRespZ yz₀.2 yz₁.2) * β (mkRespY yz₀.1 yz₁.1) ≤
          ∑ yz ∈ E₀, p (false, yz.1, yz.2) + ∑ yz ∈ E₁, p (true, yz.1, yz.2) := by
  rw [inUCModel_iff_inUCBilinear]
  constructor
  · rintro ⟨α, hα, β, hβ, q, hq, hp_eq⟩
    exact ⟨α, hα, β, hβ, (binary_transport_iff_cuts p hp α hα β hβ).1 ⟨q, hq, hp_eq⟩⟩
  · rintro ⟨α, hα, β, hβ, hcuts⟩
    obtain ⟨q, hq, hp_eq⟩ := (binary_transport_iff_cuts p hp α hα β hβ).2 hcuts
    exact ⟨α, hα, β, hβ, q, hq, hp_eq⟩

end BinaryUC

end UCConstraints
