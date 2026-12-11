/-
Copyright (c) 2026 Michael C. Sachs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import UCConstraints.BinaryCubeAlgebraic

/-!
# Eliminating a coupling: Fourier–Motzkin

In the coordinates of the previous chapter, a distribution `p` is UC exactly when there are
six numbers `(a₀, a₁, s, b₀, b₁, t)` satisfying the 256 cut inequalities. This chapter
removes one of the six, the coupling `t`, exactly.

The key observation is that `β = betaOf b₀ b₁ t` is affine in `t`, so once
`(a₀, a₁, b₀, b₁, s)` are fixed, every cut is a *linear* inequality in `t`:
`w · t ≤ r`, with `w = cutW a₀ a₁ s E` and `r = cutR p a₀ a₁ b₀ b₁ s E`. A real number `t`
in an interval satisfying finitely many such inequalities exists exactly when every lower
bound is below every upper bound. This is one step of Fourier–Motzkin elimination. Here it
is done without dividing by `w`: a lower bound `r_j / w_j ≤ t` (from `w_j < 0`) and an upper
bound `t ≤ r_i / w_i` (from `w_i > 0`) are compared by cross-multiplying, so no case
analysis on signs leaks into the final statement.

## Results

1. `exists_Icc_bounds_iff` and `exists_Icc_linear_cuts_iff`: one-variable elimination for
   finitely many bounds, and for finitely many linear inequalities.
2. `exists_decoupled_st_iff` and `exists_decoupled_st_eliminated_iff`: when every bound
   involves only `s` or only `t`, the two can be eliminated separately. In R, the 104 cuts
   of 9 orbits have this form; that fact is computed by `uc_build_cuts()` in `r-pkg/`, not
   proved here, and the lemmas are not applied to those cuts in Lean.
3. `binary_UC_iff_5d_t_eliminated`: `p` is UC exactly when some `(a₀, a₁, b₀, b₁, s)` satisfy
   the cross-multiplied inequalities obtained from all 256 cuts. This leaves a question in
   five real unknowns.
4. `uc_singleton_cut`, cuts 9 and 10 of Orbit 7, and `uc_orbit1_orbit7_4d_necessary`, which
   eliminates both `s` and `t` from four Orbit-7 cuts and gives a necessary condition in
   `(a₀, a₁, b₀, b₁)` alone.

The remaining existential questions, over `s` and then over `(a₀, a₁, b₀, b₁)`, have no
closed form here. The R package decides them numerically.
-/

namespace UCConstraints

section BinaryCubeElimination

/-!
## One-variable elimination
-/

/-- **One-variable elimination for bounds.**
For nonempty finite index sets `ι` and `κ` (or simply including `lo₀ ≤ s` and `s ≤ hi₀`),
a real number `s ∈ [lo₀, hi₀]` satisfies all lower bounds `L i ≤ s` (`i ∈ I`) and all
upper bounds `s ≤ U j` (`j ∈ J`) if and only if `lo₀ ≤ hi₀`, every `lo₀ ≤ U j`,
every `L i ≤ hi₀`, and every `L i ≤ U j`. -/
theorem exists_Icc_bounds_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (lo₀ hi₀ : ℝ) (L : ι → ℝ) (U : κ → ℝ) :
    (∃ s : ℝ, lo₀ ≤ s ∧ s ≤ hi₀ ∧ (∀ i : ι, L i ≤ s) ∧ (∀ j : κ, s ≤ U j)) ↔
      lo₀ ≤ hi₀ ∧ (∀ j : κ, lo₀ ≤ U j) ∧ (∀ i : ι, L i ≤ hi₀) ∧ (∀ (i : ι) (j : κ), L i ≤ U j) := by
  constructor
  · rintro ⟨s, hs0, hs1, hL, hU⟩
    exact ⟨le_trans hs0 hs1, fun j => le_trans hs0 (hU j), fun i => le_trans (hL i) hs1,
      fun i j => le_trans (hL i) (hU j)⟩
  · rintro ⟨h01, h0U, hL1, hLU⟩
    -- Represent the lower-bound supremum over `Option ι` (`none ↦ lo₀`, `some i ↦ L i`)
    let L' : Option ι → ℝ := fun o => match o with
      | none => lo₀
      | some i => L i
    have hne : (Finset.univ : Finset (Option ι)).Nonempty := ⟨none, Finset.mem_univ none⟩
    let s : ℝ := Finset.univ.sup' hne L'
    refine ⟨s, ?_, ?_, ?_, ?_⟩
    · exact Finset.le_sup' L' (Finset.mem_univ (none : Option ι))
    · refine Finset.sup'_le hne L' fun o _ => ?_
      cases o with
      | none => exact h01
      | some i => exact hL1 i
    · intro i
      exact Finset.le_sup' L' (Finset.mem_univ (some i))
    · intro j
      refine Finset.sup'_le hne L' fun o _ => ?_
      cases o with
      | none => exact h0U j
      | some i => exact hLU i j

/-!
## Decoupled bounds

If every inequality bounds only `s` or only `t`, the two couplings can be chosen separately.
This is the situation, computed in R, for the 104 cuts in the 9 orbits
`{1, 5, 7, 9, 10, 11, 15, 16, 23}`. The lemmas here are stated for arbitrary families of
bounds and are not applied to those cuts.
-/

/-- **Separating `s` and `t`.** If the bounds on `(s, t)` split into bounds on `s` alone and
bounds on `t` alone, then admissible `(s, t)` satisfying them exist exactly when an
admissible `s` satisfying its bounds exists and an admissible `t` satisfying its bounds
exists. -/
theorem exists_decoupled_st_iff
    {ιS κS ιT κT : Type*} [Fintype ιS] [Fintype κS] [Fintype ιT] [Fintype κT]
    (a₀ a₁ b₀ b₁ : ℝ)
    (Ls : ιS → ℝ) (Us : κS → ℝ) (Lt : ιT → ℝ) (Ut : κT → ℝ) :
    (∃ s t : ℝ,
      alphaOf a₀ a₁ s ∈ stdSimplex ℝ (RespZ Bool Bool) ∧
      betaOf b₀ b₁ t ∈ stdSimplex ℝ (RespY Bool Bool) ∧
      (∀ i : ιS, Ls i ≤ s) ∧ (∀ j : κS, s ≤ Us j) ∧
      (∀ k : ιT, Lt k ≤ t) ∧ (∀ l : κT, t ≤ Ut l)) ↔
      (∃ s : ℝ, 0 ≤ s ∧ a₀ + a₁ - 1 ≤ s ∧ s ≤ a₀ ∧ s ≤ a₁ ∧
        (∀ i : ιS, Ls i ≤ s) ∧ (∀ j : κS, s ≤ Us j)) ∧
      (∃ t : ℝ, 0 ≤ t ∧ b₀ + b₁ - 1 ≤ t ∧ t ≤ b₀ ∧ t ≤ b₁ ∧
        (∀ k : ιT, Lt k ≤ t) ∧ (∀ l : κT, t ≤ Ut l)) := by
  simp_rw [alphaOf_mem_iff, betaOf_mem_iff]
  constructor
  · rintro ⟨s, t, hs, ht, hLs, hUs, hLt, hUt⟩
    exact ⟨⟨s, hs.1, hs.2.2.2, hs.2.1, hs.2.2.1, hLs, hUs⟩,
           ⟨t, ht.1, ht.2.2.2, ht.2.1, ht.2.2.1, hLt, hUt⟩⟩
  · rintro ⟨⟨s, hs0, hsum_a, hsa0, hsa1, hLs, hUs⟩,
            ⟨t, ht0, hsum_b, htb0, htb1, hLt, hUt⟩⟩
    exact ⟨s, t, ⟨hs0, hsa0, hsa1, hsum_a⟩, ⟨ht0, htb0, htb1, hsum_b⟩, hLs, hUs, hLt, hUt⟩

/-- **Eliminating both couplings from decoupled bounds.** Combining `exists_decoupled_st_iff`
with `exists_Icc_bounds_iff` and the Fréchet intervals of `s` and `t` turns the existence of
`(s, t)` into finitely many pairwise comparisons of bounds. -/
theorem exists_decoupled_st_eliminated_iff
    {ιS κS ιT κT : Type*} [Fintype ιS] [Fintype κS] [Fintype ιT] [Fintype κT]
    (a₀ a₁ b₀ b₁ : ℝ)
    (Ls : ιS → ℝ) (Us : κS → ℝ) (Lt : ιT → ℝ) (Ut : κT → ℝ) :
    (∃ s t : ℝ,
      alphaOf a₀ a₁ s ∈ stdSimplex ℝ (RespZ Bool Bool) ∧
      betaOf b₀ b₁ t ∈ stdSimplex ℝ (RespY Bool Bool) ∧
      (∀ i : ιS, Ls i ≤ s) ∧ (∀ j : κS, s ≤ Us j) ∧
      (∀ k : ιT, Lt k ≤ t) ∧ (∀ l : κT, t ≤ Ut l)) ↔
      (0 ≤ a₀ ∧ 0 ≤ a₁ ∧ a₀ ≤ 1 ∧ a₁ ≤ 1 ∧
        (∀ j : κS, 0 ≤ Us j ∧ a₀ + a₁ - 1 ≤ Us j) ∧
        (∀ i : ιS, Ls i ≤ a₀ ∧ Ls i ≤ a₁) ∧
        (∀ i : ιS, ∀ j : κS, Ls i ≤ Us j)) ∧
      (0 ≤ b₀ ∧ 0 ≤ b₁ ∧ b₀ ≤ 1 ∧ b₁ ≤ 1 ∧
        (∀ l : κT, 0 ≤ Ut l ∧ b₀ + b₁ - 1 ≤ Ut l) ∧
        (∀ k : ιT, Lt k ≤ b₀ ∧ Lt k ≤ b₁) ∧
        (∀ k : ιT, ∀ l : κT, Lt k ≤ Ut l)) := by
  rw [exists_decoupled_st_iff]
  let L_S : Unit ⊕ ιS → ℝ := fun x => match x with
    | Sum.inl () => a₀ + a₁ - 1
    | Sum.inr i => Ls i
  let U_S : Unit ⊕ κS → ℝ := fun x => match x with
    | Sum.inl () => a₁
    | Sum.inr j => Us j
  let L_T : Unit ⊕ ιT → ℝ := fun x => match x with
    | Sum.inl () => b₀ + b₁ - 1
    | Sum.inr k => Lt k
  let U_T : Unit ⊕ κT → ℝ := fun x => match x with
    | Sum.inl () => b₁
    | Sum.inr l => Ut l
  have hs_iff : (∃ s : ℝ, 0 ≤ s ∧ a₀ + a₁ - 1 ≤ s ∧ s ≤ a₀ ∧ s ≤ a₁ ∧
      (∀ i : ιS, Ls i ≤ s) ∧ (∀ j : κS, s ≤ Us j)) ↔
      (∃ s : ℝ, 0 ≤ s ∧ s ≤ a₀ ∧ (∀ x, L_S x ≤ s) ∧ (∀ y, s ≤ U_S y)) := by
    constructor
    · rintro ⟨s, h0, hsum, ha0, ha1, hL, hU⟩
      refine ⟨s, h0, ha0, fun x => ?_, fun y => ?_⟩
      · cases x with | inl _ => exact hsum | inr i => exact hL i
      · cases y with | inl _ => exact ha1 | inr j => exact hU j
    · rintro ⟨s, h0, ha0, hL, hU⟩
      exact ⟨s, h0, hL (Sum.inl ()), ha0, hU (Sum.inl ()),
        fun i => hL (Sum.inr i), fun j => hU (Sum.inr j)⟩
  have ht_iff : (∃ t : ℝ, 0 ≤ t ∧ b₀ + b₁ - 1 ≤ t ∧ t ≤ b₀ ∧ t ≤ b₁ ∧
      (∀ k : ιT, Lt k ≤ t) ∧ (∀ l : κT, t ≤ Ut l)) ↔
      (∃ t : ℝ, 0 ≤ t ∧ t ≤ b₀ ∧ (∀ x, L_T x ≤ t) ∧ (∀ y, t ≤ U_T y)) := by
    constructor
    · rintro ⟨t, h0, hsum, hb0, hb1, hL, hU⟩
      refine ⟨t, h0, hb0, fun x => ?_, fun y => ?_⟩
      · cases x with | inl _ => exact hsum | inr k => exact hL k
      · cases y with | inl _ => exact hb1 | inr l => exact hU l
    · rintro ⟨t, h0, hb0, hL, hU⟩
      exact ⟨t, h0, hL (Sum.inl ()), hb0, hU (Sum.inl ()),
        fun k => hL (Sum.inr k), fun l => hU (Sum.inr l)⟩
  rw [hs_iff, ht_iff, exists_Icc_bounds_iff, exists_Icc_bounds_iff]
  constructor
  · rintro ⟨⟨ha0, hE0, hL0, hLU⟩, ⟨hb0, hE0', hL0', hLU'⟩⟩
    refine ⟨⟨ha0, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨hb0, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · exact hE0 (Sum.inl ())
    · have := hLU (Sum.inl ()) (Sum.inl ()); dsimp [L_S, U_S] at this; linarith
    · have := hL0 (Sum.inl ()); dsimp [L_S] at this; linarith
    · intro j; exact ⟨hE0 (Sum.inr j), hLU (Sum.inl ()) (Sum.inr j)⟩
    · intro i; exact ⟨hL0 (Sum.inr i), hLU (Sum.inr i) (Sum.inl ())⟩
    · intro i j; exact hLU (Sum.inr i) (Sum.inr j)
    · exact hE0' (Sum.inl ())
    · have := hLU' (Sum.inl ()) (Sum.inl ()); dsimp [L_T, U_T] at this; linarith
    · have := hL0' (Sum.inl ()); dsimp [L_T] at this; linarith
    · intro l; exact ⟨hE0' (Sum.inr l), hLU' (Sum.inl ()) (Sum.inr l)⟩
    · intro k; exact ⟨hL0' (Sum.inr k), hLU' (Sum.inr k) (Sum.inl ())⟩
    · intro k l; exact hLU' (Sum.inr k) (Sum.inr l)
  · rintro ⟨⟨ha0, ha1, ha01, ha11, hUj, hLi, hLij⟩, ⟨hb0, hb1, hb01, hb11, hUl, hLk, hLkl⟩⟩
    refine ⟨⟨ha0, fun y => ?_, fun x => ?_, fun x y => ?_⟩,
            ⟨hb0, fun y => ?_, fun x => ?_, fun x y => ?_⟩⟩
    · cases y with | inl _ => exact ha1 | inr j => exact (hUj j).1
    · cases x with | inl _ => dsimp [L_S]; linarith | inr i => exact (hLi i).1
    · cases x with
      | inl _ => cases y with | inl _ => dsimp [L_S, U_S]; linarith | inr j => exact (hUj j).2
      | inr i => cases y with | inl _ => exact (hLi i).2 | inr j => exact hLij i j
    · cases y with | inl _ => exact hb1 | inr l => exact (hUl l).1
    · cases x with | inl _ => dsimp [L_T]; linarith | inr k => exact (hLk k).1
    · cases x with
      | inl _ => cases y with | inl _ => dsimp [L_T, U_T]; linarith | inr l => exact (hUl l).2
      | inr k => cases y with | inl _ => exact (hLk k).2 | inr l => exact hLkl k l

/-- **One-variable elimination for linear inequalities, without division.** There is a `t`
in `[lo₀, hi₀]` with `w i * t ≤ r i` for all `i` exactly when: the interval is nonempty;
each inequality with `w i > 0` holds at `lo₀`; each with `w i < 0` holds at `hi₀`; each with
`w i = 0` has `r i ≥ 0`; and each lower bound is below each upper bound, compared by
cross-multiplying. -/
theorem exists_Icc_linear_cuts_iff {ι : Type*} [Fintype ι]
    (lo₀ hi₀ : ℝ) (w r : ι → ℝ) :
    (∃ t : ℝ, lo₀ ≤ t ∧ t ≤ hi₀ ∧ ∀ i : ι, w i * t ≤ r i) ↔
      lo₀ ≤ hi₀ ∧
      (∀ i : ι, 0 < w i → w i * lo₀ ≤ r i) ∧
      (∀ i : ι, w i < 0 → w i * hi₀ ≤ r i) ∧
      (∀ i : ι, w i = 0 → 0 ≤ r i) ∧
      (∀ i j : ι, 0 < w i → w j < 0 → w j * r i ≤ w i * r j) := by
  let L : {j : ι // w j < 0} → ℝ := fun j => r j.1 / w j.1
  let U : {i : ι // 0 < w i} → ℝ := fun i => r i.1 / w i.1
  have hlin : (∃ t : ℝ, lo₀ ≤ t ∧ t ≤ hi₀ ∧ ∀ i : ι, w i * t ≤ r i) ↔
      (∃ t : ℝ, lo₀ ≤ t ∧ t ≤ hi₀ ∧ (∀ j, L j ≤ t) ∧ (∀ i, t ≤ U i)) ∧
      (∀ i : ι, w i = 0 → 0 ≤ r i) := by
    constructor
    · rintro ⟨t, hlo, hhi, h⟩
      refine ⟨⟨t, hlo, hhi, ?_, ?_⟩, ?_⟩
      · rintro ⟨j, hj⟩
        exact (div_le_iff_of_neg hj).2 (by simpa [mul_comm] using h j)
      · rintro ⟨i, hi⟩
        exact (le_div_iff₀ hi).2 (by simpa [mul_comm] using h i)
      · intro i hi0
        have hi := h i; rw [hi0, zero_mul] at hi; exact hi
    · rintro ⟨⟨t, hlo, hhi, hL, hU⟩, h0⟩
      refine ⟨t, hlo, hhi, fun i => ?_⟩
      rcases lt_trichotomy (w i) 0 with hneg | hzero | hpos
      · have h1 := (div_le_iff_of_neg hneg).1 (hL ⟨i, hneg⟩)
        linarith
      · rw [hzero, zero_mul]; exact h0 i hzero
      · have h1 := (le_div_iff₀ hpos).1 (hU ⟨i, hpos⟩)
        linarith
  rw [hlin, exists_Icc_bounds_iff]
  constructor
  · rintro ⟨⟨h01, h0U, hL1, hLU⟩, h0⟩
    refine ⟨h01, ?_, ?_, h0, ?_⟩
    · intro i hi
      have := (le_div_iff₀ hi).1 (h0U ⟨i, hi⟩)
      linarith
    · intro j hj
      have := (div_le_iff_of_neg hj).1 (hL1 ⟨j, hj⟩)
      linarith
    · intro i j hi hj
      have hij : r j / w j ≤ r i / w i := hLU ⟨j, hj⟩ ⟨i, hi⟩
      have hi0 : w i ≠ 0 := ne_of_gt hi
      have hj0 : w j ≠ 0 := ne_of_lt hj
      have h1 : w i * (r j / w j) ≤ r i := by
        calc w i * (r j / w j) ≤ w i * (r i / w i) := mul_le_mul_of_nonneg_left hij (le_of_lt hi)
        _ = r i := mul_div_cancel₀ _ hi0
      have h2 : w j * r i ≤ w j * (w i * (r j / w j)) := mul_le_mul_of_nonpos_left h1 (le_of_lt hj)
      have h3 : w j * (w i * (r j / w j)) = w i * r j := by
        calc w j * (w i * (r j / w j)) = w i * (w j * (r j / w j)) := by ring
        _ = w i * r j := by rw [mul_div_cancel₀ _ hj0]
      linarith
  · rintro ⟨h01, hpos, hneg, h0, hpair⟩
    refine ⟨⟨h01, ?_, ?_, ?_⟩, h0⟩
    · rintro ⟨i, hi⟩
      exact (le_div_iff₀ hi).2 (by linarith [hpos i hi])
    · rintro ⟨j, hj⟩
      exact (div_le_iff_of_neg hj).2 (by linarith [hneg j hj])
    · rintro ⟨j, hj⟩ ⟨i, hi⟩
      by_contra hlt
      have hgt : r i / w i < r j / w j := lt_of_not_ge hlt
      have hi0 : w i ≠ 0 := ne_of_gt hi
      have hj0 : w j ≠ 0 := ne_of_lt hj
      have h1 : r i < w i * (r j / w j) := by
        calc r i = w i * (r i / w i) := (mul_div_cancel₀ _ hi0).symm
        _ < w i * (r j / w j) := mul_lt_mul_of_pos_left hgt hi
      have h2 : w j * (w i * (r j / w j)) < w j * r i := mul_lt_mul_of_neg_left h1 hj
      have h3 : w j * (w i * (r j / w j)) = w i * r j := by
        calc w j * (w i * (r j / w j)) = w i * (w j * (r j / w j)) := by ring
        _ = w i * r j := by rw [mul_div_cancel₀ _ hj0]
      linarith [hpair i j hi hj]

/-!
## Eliminating `t` from all 256 cuts

For a pair `E = (E₀, E₁)`, the cut inequality is rewritten as `cutW · t ≤ cutR`, where
`cutW` collects the coefficient of `t` and `cutR` everything else.
-/

/-- The right-hand side of the cut `E`: what `p` puts in `E₀` at `X = 0` and `E₁` at `X = 1`. -/
def cutRHS (p : BinCubeDist) (E : Finset (Bool × Bool) × Finset (Bool × Bool)) : ℝ :=
  ∑ yz ∈ E.1, p (false, yz.1, yz.2) + ∑ yz ∈ E.2, p (true, yz.1, yz.2)

/-- The coefficient of `t` in the trapped mass of the cut `E`. -/
def cutW (a₀ a₁ s : ℝ) (E : Finset (Bool × Bool) × Finset (Bool × Bool)) : ℝ :=
  ∑ yz₀ ∈ E.1, ∑ yz₁ ∈ E.2,
    alphaOf a₀ a₁ s (mkRespZ yz₀.2 yz₁.2) *
      (match yz₀.1, yz₁.1 with
       | false, false => 1
       | true, false => -1
       | false, true => -1
       | true, true => 1)

/-- The right-hand side minus the part of the trapped mass that does not involve `t`, so that
the cut inequality reads `cutW a₀ a₁ s E * t ≤ cutR p a₀ a₁ b₀ b₁ s E`. -/
def cutR (p : BinCubeDist) (a₀ a₁ b₀ b₁ s : ℝ)
    (E : Finset (Bool × Bool) × Finset (Bool × Bool)) : ℝ :=
  cutRHS p E -
    ∑ yz₀ ∈ E.1, ∑ yz₁ ∈ E.2,
      alphaOf a₀ a₁ s (mkRespZ yz₀.2 yz₁.2) *
        (match yz₀.1, yz₁.1 with
         | false, false => 0
         | true, false => b₁
         | false, true => b₀
         | true, true => 1 - b₀ - b₁)

private lemma betaOf_decomp (b₀ b₁ t : ℝ) (y₀ y₁ : Bool) :
    betaOf b₀ b₁ t (mkRespY y₀ y₁) =
      (match y₀, y₁ with
       | false, false => 0
       | true, false => b₁
       | false, true => b₀
       | true, true => 1 - b₀ - b₁) +
      (match y₀, y₁ with
       | false, false => 1
       | true, false => -1
       | false, true => -1
       | true, true => 1) * t := by
  cases y₀ <;> cases y₁ <;> simp [betaOf_mk] <;> ring

/-- The cut inequality for `E`, in the coordinates, is `cutW * t ≤ cutR`. -/
lemma cutBilinear_le_iff_cutW_cutR (p : BinCubeDist) (a₀ a₁ b₀ b₁ s t : ℝ)
    (E : Finset (Bool × Bool) × Finset (Bool × Bool)) :
    (∑ yz₀ ∈ E.1, ∑ yz₁ ∈ E.2,
        alphaOf a₀ a₁ s (mkRespZ yz₀.2 yz₁.2) * betaOf b₀ b₁ t (mkRespY yz₀.1 yz₁.1) ≤
      cutRHS p E) ↔
      cutW a₀ a₁ s E * t ≤ cutR p a₀ a₁ b₀ b₁ s E := by
  have hEq :
      (∑ yz₀ ∈ E.1, ∑ yz₁ ∈ E.2,
          alphaOf a₀ a₁ s (mkRespZ yz₀.2 yz₁.2) * betaOf b₀ b₁ t (mkRespY yz₀.1 yz₁.1)) =
        (∑ yz₀ ∈ E.1, ∑ yz₁ ∈ E.2,
          alphaOf a₀ a₁ s (mkRespZ yz₀.2 yz₁.2) *
            (match yz₀.1, yz₁.1 with
             | false, false => 0
             | true, false => b₁
             | false, true => b₀
             | true, true => 1 - b₀ - b₁)) +
        cutW a₀ a₁ s E * t := by
    simp_rw [betaOf_decomp, mul_add, Finset.sum_add_distrib]
    congr 1
    simp only [cutW, Finset.sum_mul, mul_assoc]
  rw [hEq]
  dsimp [cutR]
  constructor <;> intro h <;> linarith

/-- **The UC model in five unknowns.** A distribution `p` on the binary cube is UC if and only
if there are `(a₀, a₁, b₀, b₁, s)`, with `s` in its Fréchet interval and the interval of `t`
nonempty, satisfying the inequalities that eliminate `t` from all 256 cuts: each cut with
positive `t`-coefficient holds at the smallest admissible `t`, each with negative coefficient
at the largest, each with zero coefficient outright, and every pair of a lower and an upper
bound on `t` is consistent. -/
theorem binary_UC_iff_5d_t_eliminated (p : BinCubeDist)
    (hp : p ∈ stdSimplex ℝ (Bool × Bool × Bool)) :
    InUCModel p ↔
      ∃ a₀ a₁ b₀ b₁ s : ℝ,
        0 ≤ s ∧ s ≤ a₀ ∧ s ≤ a₁ ∧ a₀ + a₁ - 1 ≤ s ∧
        max (0 : ℝ) (b₀ + b₁ - 1) ≤ min b₀ b₁ ∧
        (∀ E : Finset (Bool × Bool) × Finset (Bool × Bool),
          0 < cutW a₀ a₁ s E →
            cutW a₀ a₁ s E * max (0 : ℝ) (b₀ + b₁ - 1) ≤ cutR p a₀ a₁ b₀ b₁ s E) ∧
        (∀ E : Finset (Bool × Bool) × Finset (Bool × Bool),
          cutW a₀ a₁ s E < 0 →
            cutW a₀ a₁ s E * min b₀ b₁ ≤ cutR p a₀ a₁ b₀ b₁ s E) ∧
        (∀ E : Finset (Bool × Bool) × Finset (Bool × Bool),
          cutW a₀ a₁ s E = 0 → 0 ≤ cutR p a₀ a₁ b₀ b₁ s E) ∧
        (∀ E F : Finset (Bool × Bool) × Finset (Bool × Bool),
          0 < cutW a₀ a₁ s E → cutW a₀ a₁ s F < 0 →
            cutW a₀ a₁ s F * cutR p a₀ a₁ b₀ b₁ s E ≤
              cutW a₀ a₁ s E * cutR p a₀ a₁ b₀ b₁ s F) := by
  rw [binary_UC_iff_cuts p hp]
  constructor
  · rintro ⟨α, hα, β, hβ, hcuts⟩
    obtain ⟨a₀, a₁, s, _, _, hs0, hsa0, hsa1, hsum_a, rfl⟩ := exists_alphaOf_eq hα
    obtain ⟨b₀, b₁, t, _, _, ht0, htb0, htb1, hsum_b, rfl⟩ := exists_betaOf_eq hβ
    have ht_mem : ∃ t : ℝ, max (0 : ℝ) (b₀ + b₁ - 1) ≤ t ∧ t ≤ min b₀ b₁ ∧
        ∀ E : Finset (Bool × Bool) × Finset (Bool × Bool),
          cutW a₀ a₁ s E * t ≤ cutR p a₀ a₁ b₀ b₁ s E := by
      refine ⟨t, max_le ht0 hsum_b, le_min htb0 htb1, fun E => ?_⟩
      exact (cutBilinear_le_iff_cutW_cutR p a₀ a₁ b₀ b₁ s t E).1 (hcuts E.1 E.2)
    rw [exists_Icc_linear_cuts_iff] at ht_mem
    exact ⟨a₀, a₁, b₀, b₁, s, hs0, hsa0, hsa1, hsum_a, ht_mem⟩
  · rintro ⟨a₀, a₁, b₀, b₁, s, hs0, hsa0, hsa1, hsum_a, htbds⟩
    rw [← exists_Icc_linear_cuts_iff] at htbds
    rcases htbds with ⟨t, ht_lo, ht_hi, htcuts⟩
    have hα : alphaOf a₀ a₁ s ∈ stdSimplex ℝ (RespZ Bool Bool) :=
      (alphaOf_mem_iff a₀ a₁ s).2 ⟨hs0, hsa0, hsa1, hsum_a⟩
    have hβ : betaOf b₀ b₁ t ∈ stdSimplex ℝ (RespY Bool Bool) :=
      (betaOf_mem_iff b₀ b₁ t).2
        ⟨le_trans (le_max_left _ _) ht_lo,
         le_trans ht_hi (min_le_left _ _),
         le_trans ht_hi (min_le_right _ _),
         le_trans (le_max_right _ _) ht_lo⟩
    refine ⟨alphaOf a₀ a₁ s, hα, betaOf b₀ b₁ t, hβ, fun E₀ E₁ => ?_⟩
    exact (cutBilinear_le_iff_cutW_cutR p a₀ a₁ b₀ b₁ s t (E₀, E₁)).2 (htcuts (E₀, E₁))

/-!
## Single cuts and a necessary condition in four unknowns

A *singleton* cut takes one bin in each arm. The only pile trapped is the one whose two bins
these are, so its mass is at most the two cells together. The Orbit-14 cuts, such as cuts
22, 44, 118 and 125, are of this form.
-/

/-- **The 16 singleton cuts.** One pile, the one whose bins are `(0, y₀, z₀)` and
`(1, y₁, z₁)`, weighs at most `p(0, y₀, z₀) + p(1, y₁, z₁)`. -/
theorem uc_singleton_cut {p : BinCubeDist} {a₀ a₁ s b₀ b₁ t : ℝ}
    (hcuts : ∀ (E₀ E₁ : Finset (Bool × Bool)),
      ∑ yz₀ ∈ E₀, ∑ yz₁ ∈ E₁,
        alphaOf a₀ a₁ s (mkRespZ yz₀.2 yz₁.2) * betaOf b₀ b₁ t (mkRespY yz₀.1 yz₁.1) ≤
        ∑ yz ∈ E₀, p (false, yz.1, yz.2) + ∑ yz ∈ E₁, p (true, yz.1, yz.2))
    (y₀ z₀ y₁ z₁ : Bool) :
    alphaOf a₀ a₁ s (mkRespZ z₀ z₁) * betaOf b₀ b₁ t (mkRespY y₀ y₁) ≤
      p (false, y₀, z₀) + p (true, y₁, z₁) := by
  have h := hcuts {(y₀, z₀)} {(y₁, z₁)}
  simpa only [Finset.sum_singleton] using h

/-- **Cut 9 (Orbit 7).** `E₀ = {(0, 0), (1, 0)}` (`Z(0) = 0`) and `E₁ = {(1, 0), (0, 1)}`
(`Y(1) ≠ Z(1)`). The trapped mass does not involve `t`. -/
theorem uc_orbit7_cut9 {p : BinCubeDist} {a₀ a₁ s b₀ b₁ t : ℝ}
    (hcuts : ∀ (E₀ E₁ : Finset (Bool × Bool)),
      ∑ yz₀ ∈ E₀, ∑ yz₁ ∈ E₁,
        alphaOf a₀ a₁ s (mkRespZ yz₀.2 yz₁.2) * betaOf b₀ b₁ t (mkRespY yz₀.1 yz₁.1) ≤
        ∑ yz ∈ E₀, p (false, yz.1, yz.2) + ∑ yz ∈ E₁, p (true, yz.1, yz.2)) :
    (a₀ - s) * b₁ + s * (1 - b₁) ≤
      p (false, false, false) + p (false, true, false) +
      p (true, true, false) + p (true, false, true) := by
  let E₀ : Finset (Bool × Bool) := {(false, false), (true, false)}
  let E₁ : Finset (Bool × Bool) := {(true, false), (false, true)}
  have h := hcuts E₀ E₁
  have hE0 : ∀ (f : Bool × Bool → ℝ), ∑ yz ∈ E₀, f yz = f (false, false) + f (true, false) := by
    intro f; dsimp [E₀]; rw [Finset.sum_insert (by simp), Finset.sum_singleton]
  have hE1 : ∀ (f : Bool × Bool → ℝ), ∑ yz ∈ E₁, f yz = f (true, false) + f (false, true) := by
    intro f; dsimp [E₁]; rw [Finset.sum_insert (by simp), Finset.sum_singleton]
  simp_rw [hE0] at h
  simp_rw [hE1] at h
  simp only [alphaOf_mk, betaOf_mk] at h
  linarith

/-- **Cut 10 (Orbit 7).** `E₀ = {(0, 0), (0, 1)}` (`Y(0) = 0`) and `E₁ = {(1, 0), (0, 1)}`
(`Y(1) ≠ Z(1)`). The trapped mass does not involve `s`. -/
theorem uc_orbit7_cut10 {p : BinCubeDist} {a₀ a₁ s b₀ b₁ t : ℝ}
    (hcuts : ∀ (E₀ E₁ : Finset (Bool × Bool)),
      ∑ yz₀ ∈ E₀, ∑ yz₁ ∈ E₁,
        alphaOf a₀ a₁ s (mkRespZ yz₀.2 yz₁.2) * betaOf b₀ b₁ t (mkRespY yz₀.1 yz₁.1) ≤
        ∑ yz ∈ E₀, p (false, yz.1, yz.2) + ∑ yz ∈ E₁, p (true, yz.1, yz.2)) :
    (b₀ - t) * a₁ + t * (1 - a₁) ≤
      p (false, false, false) + p (false, false, true) +
      p (true, true, false) + p (true, false, true) := by
  let E₀ : Finset (Bool × Bool) := {(false, false), (false, true)}
  let E₁ : Finset (Bool × Bool) := {(true, false), (false, true)}
  have h := hcuts E₀ E₁
  have hE0 : ∀ (f : Bool × Bool → ℝ), ∑ yz ∈ E₀, f yz = f (false, false) + f (false, true) := by
    intro f; dsimp [E₀]; rw [Finset.sum_insert (by simp), Finset.sum_singleton]
  have hE1 : ∀ (f : Bool × Bool → ℝ), ∑ yz ∈ E₁, f yz = f (true, false) + f (false, true) := by
    intro f; dsimp [E₁]; rw [Finset.sum_insert (by simp), Finset.sum_singleton]
  simp_rw [hE0] at h
  simp_rw [hE1] at h
  simp only [alphaOf_mk, betaOf_mk] at h
  linarith

/-- **A necessary condition in four unknowns.** For every UC distribution there are
interventional marginals `(a₀, a₁, b₀, b₁)` in `[0, 1]` satisfying the eight single-cell
bounds and the four Orbit-7 cuts 141, 9, 143 and 10 with `s` and `t` eliminated. Each of
these cuts is linear in one coupling, so eliminating it means evaluating the cut at the end
of the Fréchet interval that the sign of its coefficient picks out. -/
theorem uc_orbit1_orbit7_4d_necessary {p : BinCubeDist}
    (hp : p ∈ stdSimplex ℝ (Bool × Bool × Bool)) (huc : InUCModel p) :
    ∃ a₀ a₁ b₀ b₁ : ℝ,
      a₀ ∈ Set.Icc (0 : ℝ) 1 ∧ a₁ ∈ Set.Icc (0 : ℝ) 1 ∧
      b₀ ∈ Set.Icc (0 : ℝ) 1 ∧ b₁ ∈ Set.Icc (0 : ℝ) 1 ∧
      -- Evans 4.2 single-cell constraints at X = 0 and X = 1:
      p (false, false, false) ≤ a₀ * b₀ ∧
      p (false, false, true) ≤ (1 - a₀) * b₀ ∧
      p (false, true, false) ≤ a₀ * (1 - b₀) ∧
      p (false, true, true) ≤ (1 - a₀) * (1 - b₀) ∧
      p (true, false, false) ≤ a₁ * b₁ ∧
      p (true, false, true) ≤ (1 - a₁) * b₁ ∧
      p (true, true, false) ≤ a₁ * (1 - b₁) ∧
      p (true, true, true) ≤ (1 - a₁) * (1 - b₁) ∧
      -- Exact (s, t)-eliminated bounds from Orbit 7 cuts {141, 9, 143, 10}:
      (1 / 2 ≤ b₁ → (2 * b₁ - 1) * max (0 : ℝ) (a₀ + a₁ - 1) ≤
        (p (false, false, false) + p (false, true, false) +
          p (true, false, false) + p (true, true, true)) - a₀ * (1 - b₁)) ∧
      (b₁ ≤ 1 / 2 → (2 * b₁ - 1) * min a₀ a₁ ≤
        (p (false, false, false) + p (false, true, false) +
          p (true, false, false) + p (true, true, true)) - a₀ * (1 - b₁)) ∧
      (b₁ ≤ 1 / 2 → (1 - 2 * b₁) * max (0 : ℝ) (a₀ + a₁ - 1) ≤
        (p (false, false, false) + p (false, true, false) +
          p (true, true, false) + p (true, false, true)) - a₀ * b₁) ∧
      (1 / 2 ≤ b₁ → (1 - 2 * b₁) * min a₀ a₁ ≤
        (p (false, false, false) + p (false, true, false) +
          p (true, true, false) + p (true, false, true)) - a₀ * b₁) ∧
      (1 / 2 ≤ a₁ → (2 * a₁ - 1) * max (0 : ℝ) (b₀ + b₁ - 1) ≤
        (p (false, false, false) + p (false, false, true) +
          p (true, false, false) + p (true, true, true)) - b₀ * (1 - a₁)) ∧
      (a₁ ≤ 1 / 2 → (2 * a₁ - 1) * min b₀ b₁ ≤
        (p (false, false, false) + p (false, false, true) +
          p (true, false, false) + p (true, true, true)) - b₀ * (1 - a₁)) ∧
      (a₁ ≤ 1 / 2 → (1 - 2 * a₁) * max (0 : ℝ) (b₀ + b₁ - 1) ≤
        (p (false, false, false) + p (false, false, true) +
          p (true, true, false) + p (true, false, true)) - b₀ * a₁) ∧
      (1 / 2 ≤ a₁ → (1 - 2 * a₁) * min b₀ b₁ ≤
        (p (false, false, false) + p (false, false, true) +
          p (true, true, false) + p (true, false, true)) - b₀ * a₁) := by
  have hev := inUCModel_implies_evansSingleCell hp huc
  obtain ⟨α, hα, β, hβ, hcuts⟩ := (binary_UC_iff_cuts p hp).1 huc
  obtain ⟨a₀, a₁, s, ha₀, ha₁, hs0, hsa0, hsa1, hsum_a, rfl⟩ := exists_alphaOf_eq hα
  obtain ⟨b₀, b₁, t, hb₀, hb₁, ht0, htb0, htb1, hsum_b, rfl⟩ := exists_betaOf_eq hβ
  have h141 := uc_orbit7_cut141 hcuts
  have h9 := uc_orbit7_cut9 hcuts
  have h143 := uc_orbit7_cut143 hcuts
  have h10 := uc_orbit7_cut10 hcuts
  -- Also prove Evans bounds directly for THESE (a₀, a₁, b₀, b₁) via singleton / 3-cell cuts:
  have h000 : p (false, false, false) ≤ a₀ * b₀ := by
    let E₀ : Finset (Bool × Bool) := {(true, false), (false, true), (true, true)}
    have h := hcuts E₀ Finset.univ
    have hE0 : ∀ f : Bool × Bool → ℝ, ∑ yz ∈ E₀, f yz = f (true, false) + f (false, true) + f (true, true) := by
      intro f; dsimp [E₀]; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
    simp_rw [hE0] at h
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk] at h
    ring_nf at h
    have htot := hp.2; rw [sum_bool_triple] at htot; linarith
  have h001 : p (false, false, true) ≤ (1 - a₀) * b₀ := by
    let E₀ : Finset (Bool × Bool) := {(false, false), (true, false), (true, true)}
    have h := hcuts E₀ Finset.univ
    have hE0 : ∀ f : Bool × Bool → ℝ, ∑ yz ∈ E₀, f yz = f (false, false) + f (true, false) + f (true, true) := by
      intro f; dsimp [E₀]; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
    simp_rw [hE0] at h
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk] at h
    ring_nf at h
    have htot := hp.2; rw [sum_bool_triple] at htot; linarith
  have h010 : p (false, true, false) ≤ a₀ * (1 - b₀) := by
    let E₀ : Finset (Bool × Bool) := {(false, false), (false, true), (true, true)}
    have h := hcuts E₀ Finset.univ
    have hE0 : ∀ f : Bool × Bool → ℝ, ∑ yz ∈ E₀, f yz = f (false, false) + f (false, true) + f (true, true) := by
      intro f; dsimp [E₀]; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
    simp_rw [hE0] at h
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk] at h
    ring_nf at h
    have htot := hp.2; rw [sum_bool_triple] at htot; linarith
  have h011 : p (false, true, true) ≤ (1 - a₀) * (1 - b₀) := by
    let E₀ : Finset (Bool × Bool) := {(false, false), (true, false), (false, true)}
    have h := hcuts E₀ Finset.univ
    have hE0 : ∀ f : Bool × Bool → ℝ, ∑ yz ∈ E₀, f yz = f (false, false) + f (true, false) + f (false, true) := by
      intro f; dsimp [E₀]; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
    simp_rw [hE0] at h
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk] at h
    ring_nf at h
    have htot := hp.2; rw [sum_bool_triple] at htot; linarith
  have h100 : p (true, false, false) ≤ a₁ * b₁ := by
    let E₁ : Finset (Bool × Bool) := {(true, false), (false, true), (true, true)}
    have h := hcuts Finset.univ E₁
    have hE1 : ∀ f : Bool × Bool → ℝ, ∑ yz ∈ E₁, f yz = f (true, false) + f (false, true) + f (true, true) := by
      intro f; dsimp [E₁]; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
    simp_rw [hE1] at h
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk] at h
    ring_nf at h
    have htot := hp.2; rw [sum_bool_triple] at htot; linarith
  have h101 : p (true, false, true) ≤ (1 - a₁) * b₁ := by
    let E₁ : Finset (Bool × Bool) := {(false, false), (true, false), (true, true)}
    have h := hcuts Finset.univ E₁
    have hE1 : ∀ f : Bool × Bool → ℝ, ∑ yz ∈ E₁, f yz = f (false, false) + f (true, false) + f (true, true) := by
      intro f; dsimp [E₁]; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
    simp_rw [hE1] at h
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk] at h
    ring_nf at h
    have htot := hp.2; rw [sum_bool_triple] at htot; linarith
  have h110 : p (true, true, false) ≤ a₁ * (1 - b₁) := by
    let E₁ : Finset (Bool × Bool) := {(false, false), (false, true), (true, true)}
    have h := hcuts Finset.univ E₁
    have hE1 : ∀ f : Bool × Bool → ℝ, ∑ yz ∈ E₁, f yz = f (false, false) + f (false, true) + f (true, true) := by
      intro f; dsimp [E₁]; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
    simp_rw [hE1] at h
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk] at h
    ring_nf at h
    have htot := hp.2; rw [sum_bool_triple] at htot; linarith
  have h111 : p (true, true, true) ≤ (1 - a₁) * (1 - b₁) := by
    let E₁ : Finset (Bool × Bool) := {(false, false), (true, false), (false, true)}
    have h := hcuts Finset.univ E₁
    have hE1 : ∀ f : Bool × Bool → ℝ, ∑ yz ∈ E₁, f yz = f (false, false) + f (true, false) + f (false, true) := by
      intro f; dsimp [E₁]; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
    simp_rw [hE1] at h
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, alphaOf_mk, betaOf_mk] at h
    ring_nf at h
    have htot := hp.2; rw [sum_bool_triple] at htot; linarith
  refine ⟨a₀, a₁, b₀, b₁, ha₀, ha₁, hb₀, hb₁,
    h000, h001, h010, h011, h100, h101, h110, h111,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hb
    have hmul : (2 * b₁ - 1) * max (0 : ℝ) (a₀ + a₁ - 1) ≤ (2 * b₁ - 1) * s :=
      mul_le_mul_of_nonneg_left (max_le hs0 hsum_a) (by linarith)
    linarith
  · intro hb
    have hmul : (2 * b₁ - 1) * min a₀ a₁ ≤ (2 * b₁ - 1) * s := by nlinarith [le_min hsa0 hsa1]
    linarith
  · intro hb
    have hmul : (1 - 2 * b₁) * max (0 : ℝ) (a₀ + a₁ - 1) ≤ (1 - 2 * b₁) * s :=
      mul_le_mul_of_nonneg_left (max_le hs0 hsum_a) (by linarith)
    linarith
  · intro hb
    have hmul : (1 - 2 * b₁) * min a₀ a₁ ≤ (1 - 2 * b₁) * s := by nlinarith [le_min hsa0 hsa1]
    linarith
  · intro ha
    have hmul : (2 * a₁ - 1) * max (0 : ℝ) (b₀ + b₁ - 1) ≤ (2 * a₁ - 1) * t :=
      mul_le_mul_of_nonneg_left (max_le ht0 hsum_b) (by linarith)
    linarith
  · intro ha
    have hmul : (2 * a₁ - 1) * min b₀ b₁ ≤ (2 * a₁ - 1) * t := by nlinarith [le_min htb0 htb1]
    linarith
  · intro ha
    have hmul : (1 - 2 * a₁) * max (0 : ℝ) (b₀ + b₁ - 1) ≤ (1 - 2 * a₁) * t :=
      mul_le_mul_of_nonneg_left (max_le ht0 hsum_b) (by linarith)
    linarith
  · intro ha
    have hmul : (1 - 2 * a₁) * min b₀ b₁ ≤ (1 - 2 * a₁) * t := by nlinarith [le_min htb0 htb1]
    linarith

end BinaryCubeElimination

end UCConstraints
