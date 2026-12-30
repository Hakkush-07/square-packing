/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/
module

public import CenteredMaximal.Recursive.Grid

/-!
# Translating an integer witness to any period
-/

@[expose] public section

open Finset

namespace CenteredMaximal.Recursive

theorem score_mono {w h : ℤ} {ps : List Block}
    (hw : 0 < w) (hh : 0 < h) (hv : valid w h ps) {l r b t l' r' b' t' : ℤ}
    (al : l' ≤ l) (ar : r ≤ r') (ab : b' ≤ b) (at' : t ≤ t') (hl : l ≤ r) (hb : b ≤ t) :
    score w h ps l r b t ≤ score w h ps l' r' b' t' := by
  rw [← mass_sum hw hh hv hl hb, ← mass_sum hw hh hv (al.trans (hl.trans ar))
    (ab.trans (hb.trans at'))]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ mass_nonneg hv i)
  intro i hi
  simp only [mem_box] at hi ⊢
  omega

theorem lift_win (w h k d : ℤ) (ps : List Block)
    (hw : 0 < w) (hh : 0 < h) (hd : 0 < d) (hv : valid w h ps)
    (hwin : ∀ x y : ℤ, 0 ≤ x → x < w → 0 ≤ y → y < h →
      1 ≤ mass w h ps (x,y) ∨ ∃ r : ℤ, 0 < r ∧ r ≤ 4*(w+h) ∧
        k * 4 * r ^ 2 < d * score w h ps (x+1-r) (x+r) (y+1-r) (y+r)) :
    ∀ x y : ℤ, 1 ≤ mass w h ps (x,y) ∨ ∃ r : ℤ, 0 < r ∧ r ≤ 4*(w+h) ∧
      ((k : ℝ)/d) * 4 * (r : ℝ)^2 <
        ∑ j ∈ box (x+1-r) (x+r) (y+1-r) (y+r), (mass w h ps j : ℝ) := by
  intro x y
  rcases hwin (x%w) (y%h) (Int.emod_nonneg _ hw.ne') (Int.emod_lt_of_pos _ hw)
    (Int.emod_nonneg _ hh.ne') (Int.emod_lt_of_pos _ hh) with hp | ⟨r, hr, hr', hscore⟩
  · exact Or.inl (by rwa [← mass_mod w h ps x y])
  refine Or.inr ⟨r,hr,hr',?_⟩
  have hx : x%w + (x/w)*w = x := by rw [mul_comm]; exact Int.emod_add_mul_ediv _ _
  have hy : y%h + (y/h)*h = y := by rw [mul_comm]; exact Int.emod_add_mul_ediv _ _
  rw [← score_shift hw hh ps _ _ _ _ (x/w) (y/h),
    show x%w+1-r+x/w*w = x+1-r by omega, show x%w+r+x/w*w = x+r by omega,
    show y%h+1-r+y/h*h = y+1-r by omega, show y%h+r+y/h*h = y+r by omega] at hscore
  rw [← Int.cast_sum, mass_sum hw hh hv (by omega) (by omega),
    div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_iff₀ (show (0 : ℝ) < d by exact_mod_cast hd), mul_comm _ (d : ℝ)]
  exact_mod_cast hscore

end CenteredMaximal.Recursive
