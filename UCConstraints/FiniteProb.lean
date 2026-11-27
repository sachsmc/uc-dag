/-
Copyright (c) 2026 Michael C. Sachs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

/-!
# Finite probability preliminaries for the UC model

Probability distributions on finite types `α` are represented as vectors
`q : α → ℝ` in Mathlib's `stdSimplex ℝ α` (nonnegative entries summing to `1`).

This module provides:
* `UCConstraints.pushforward`
* `UCConstraints.prodDist`
* `UCConstraints.condProdDist`
* `UCConstraints.piProdDist` — independent product distribution on `ι → β`,
  used to construct a finite deterministic UC-SCM witnessing any bilinear
  parameterization.
* `UCConstraints.uniformDist`
-/

namespace UCConstraints

section Pushforward

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
  (f : α → β) (q : α → ℝ)

def pushforward : β → ℝ :=
  fun b => ∑ a ∈ Finset.univ.filter (fun a => f a = b), q a

omit [Fintype β] in
theorem pushforward_apply (b : β) :
    pushforward f q b = ∑ a ∈ Finset.univ.filter (fun a => f a = b), q a :=
  rfl

omit [Fintype β] in
theorem pushforward_nonneg (hq : ∀ a, 0 ≤ q a) (b : β) :
    0 ≤ pushforward f q b :=
  Finset.sum_nonneg fun a _ => hq a

theorem sum_pushforward :
    ∑ b, pushforward f q b = ∑ a, q a :=
  Finset.sum_fiberwise_of_maps_to (fun a _ => Finset.mem_univ (f a)) q

theorem pushforward_mem_stdSimplex (hq : q ∈ stdSimplex ℝ α) :
    pushforward f q ∈ stdSimplex ℝ β :=
  ⟨pushforward_nonneg f q hq.1, by rw [sum_pushforward]; exact hq.2⟩

end Pushforward

section ProdDist

variable {α β : Type*} (μ : α → ℝ) (ν : β → ℝ)

def prodDist : α × β → ℝ :=
  fun x => μ x.1 * ν x.2

@[simp] theorem prodDist_apply (a : α) (b : β) :
    prodDist μ ν (a, b) = μ a * ν b :=
  rfl

theorem sum_prodDist [Fintype α] [Fintype β] :
    ∑ x : α × β, prodDist μ ν x = (∑ a, μ a) * ∑ b, ν b := by
  rw [Fintype.sum_prod_type]
  exact (Finset.sum_mul_sum _ _ _ _).symm

theorem prodDist_mem_stdSimplex [Fintype α] [Fintype β]
    (hμ : μ ∈ stdSimplex ℝ α) (hν : ν ∈ stdSimplex ℝ β) :
    prodDist μ ν ∈ stdSimplex ℝ (α × β) :=
  ⟨fun x => mul_nonneg (hμ.1 x.1) (hν.1 x.2),
    by rw [sum_prodDist, hμ.2, hν.2, one_mul]⟩

end ProdDist

section CondProdDist

variable {α β : Type*} (μ : α → ℝ) (q : α → β → ℝ)

def condProdDist : α × β → ℝ :=
  fun x => μ x.1 * q x.1 x.2

@[simp] theorem condProdDist_apply (a : α) (b : β) :
    condProdDist μ q (a, b) = μ a * q a b :=
  rfl

theorem sum_condProdDist [Fintype α] [Fintype β] (hq_sum : ∀ a, ∑ b, q a b = 1) :
    ∑ x : α × β, condProdDist μ q x = ∑ a, μ a := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [condProdDist_apply]
  rw [← Finset.mul_sum, hq_sum a, mul_one]

theorem condProdDist_mem_stdSimplex [Fintype α] [Fintype β] (hμ : μ ∈ stdSimplex ℝ α)
    (hq : ∀ a, q a ∈ stdSimplex ℝ β) :
    condProdDist μ q ∈ stdSimplex ℝ (α × β) :=
  ⟨fun x => mul_nonneg (hμ.1 x.1) ((hq x.1).1 x.2),
    by rw [sum_condProdDist μ q (fun a => (hq a).2), hμ.2]⟩

end CondProdDist

section PiProdDist

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] (q : ι → β → ℝ)

def piProdDist : (ι → β) → ℝ :=
  fun g => ∏ i, q i (g i)

omit [DecidableEq ι] in
@[simp] theorem piProdDist_apply (g : ι → β) :
    piProdDist q g = ∏ i, q i (g i) :=
  rfl

theorem sum_piProdDist [Fintype β] :
    ∑ g : (ι → β), piProdDist q g = ∏ i, ∑ x : β, q i x :=
  (Fintype.prod_sum (fun i x => q i x)).symm

theorem piProdDist_mem_stdSimplex [Fintype β] (hq : ∀ i, q i ∈ stdSimplex ℝ β) :
    piProdDist q ∈ stdSimplex ℝ (ι → β) := by
  refine ⟨fun g => Finset.prod_nonneg fun i _ => (hq i).1 (g i), ?_⟩
  rw [sum_piProdDist]
  exact Finset.prod_eq_one fun i _ => (hq i).2

theorem sum_piProdDist_eval_eq [Fintype β] [DecidableEq β]
    (hq_sum : ∀ i, ∑ x : β, q i x = 1) (i₀ : ι) (x₀ : β) :
    ∑ g ∈ Finset.univ.filter (fun g : (ι → β) => g i₀ = x₀), piProdDist q g = q i₀ x₀ := by
  rw [Finset.sum_filter]
  let F : ι → β → ℝ := fun i x => if i = i₀ then (if x = x₀ then q i x else 0) else q i x
  have hrewrite : ∀ g : (ι → β),
      (if g i₀ = x₀ then piProdDist q g else 0) = ∏ i : ι, F i (g i) := by
    intro g
    by_cases hg : g i₀ = x₀
    · rw [if_pos hg]
      symm
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i = i₀
      · subst hi; simp only [F, if_pos rfl, if_pos hg]
      · simp only [F, if_neg hi]
    · rw [if_neg hg]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp only [F, if_pos rfl, if_neg hg]
  simp_rw [hrewrite]
  have hprod : ∑ g : (ι → β), ∏ i : ι, F i (g i) = ∏ i : ι, ∑ x : β, F i x :=
    (Fintype.prod_sum F).symm
  rw [hprod]
  refine (Finset.prod_eq_single i₀ ?_ (fun hi₀ => absurd (Finset.mem_univ i₀) hi₀)).trans ?_
  · intro i _ hi
    simp only [F, if_neg hi]
    exact hq_sum i
  · simp only [F, if_pos rfl, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end PiProdDist

section Uniform

variable (α : Type*) [Fintype α] [Nonempty α]

noncomputable def uniformDist : α → ℝ :=
  fun _ => (Fintype.card α : ℝ)⁻¹

theorem uniformDist_pos (a : α) : 0 < uniformDist α a :=
  inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)

theorem uniformDist_mem_stdSimplex : uniformDist α ∈ stdSimplex ℝ α := by
  refine ⟨fun a => (uniformDist_pos α a).le, ?_⟩
  simp only [uniformDist]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

end Uniform

end UCConstraints
