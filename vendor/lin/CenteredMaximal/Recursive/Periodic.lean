/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/
module

public import CenteredMaximal.Recursive.Grid
public import CenteredMaximal.Recursive.Assembly

/-!
# From a finite period to a lower bound in the plane

Tile a large square by periods of an integer pattern, discarding the centres
in a fixed boundary strip. The mass deficit of at least one unit per period
forces enough cells to rely on their large witnesses. The boundary strip
then accounts for an arbitrarily small fraction of the uncovered area.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ENNReal

namespace CenteredMaximal.Recursive

private theorem count_background (cells interior : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℝ)
    (hi : interior ⊆ cells) (ha : ∀ i ∈ cells, 0 ≤ a i) :
    ((interior.filter (fun i ↦ 1 ≤ a i)).card : ℝ) ≤ ∑ i ∈ cells, a i := by
  let bg := interior.filter fun i ↦ 1 ≤ a i
  calc (bg.card : ℝ) = ∑ _ ∈ bg, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ bg, a i := sum_le_sum fun i h ↦ (mem_filter.1 h).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hi)
      (fun i h _ ↦ ha i h)

private theorem boundary_area {L b : ℤ} (h : 2 * b ≤ L) :
    (L : ℝ) ^ 2 - ((box b (L-b) b (L-b)).card : ℝ) ≤ 4 * (b : ℝ) * L := by
  have hc : ((Ico b (L-b)).card : ℝ) = (L : ℝ) - b - b := by
    rw [Int.card_Ico, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    rfl
  rw [box, card_product, Nat.cast_mul, hc]
  nlinarith [sq_nonneg (b : ℝ)]

private theorem periodic_deficit {w h N L : ℤ} {ps : List Block}
    (hw : 0 < w) (hh : 0 < h) (hv : valid w h ps) (hc : cost ps < w * h)
    (hN : 0 < N) (hL : L = w*h*N) :
    (∑ i ∈ box 0 L 0 L, (mass w h ps i : ℝ)) + (N : ℝ) * L ≤ (L : ℝ) ^ 2 := by
  have hpos : 0 < L := hL ▸ mul_pos (mul_pos hw hh) hN
  have he : score w h ps 0 L 0 L = h * N * (w * N) * cost ps := by
    convert score_mult hw hh ps (h*N) (w*N) using 2 <;> rw [hL] <;> ring
  have hb : (∑ i ∈ box 0 L 0 L, mass w h ps i) + N * L ≤ L ^ 2 := by
    rw [mass_sum hw hh hv hpos.le hpos.le, he, hL]
    have hle : cost ps + 1 ≤ w * h := hc
    have hi := mul_le_mul_of_nonneg_left hle
      (show 0 ≤ h * N * (w * N) by positivity)
    linarith
  exact_mod_cast hb

/-- A periodic pattern of mean mass strictly less than one gives the desired lower
bound if every cell either has unit mass or has a witness with uniformly bounded radius.
The witness covers cells entirely, including when the centre approaches a cell edge. -/
theorem periodic_bound {w h : ℤ} {ps : List Block} {t : ℝ}
    (hw : 0 < w) (hh : 0 < h) (hv : valid w h ps) (hc : cost ps < w * h) (ht : 0 < t)
    (hwin : ∀ x y : ℤ, 1 ≤ mass w h ps (x, y) ∨
      ∃ r : ℤ, 0 < r ∧ r ≤ 4 * (w + h) ∧
        t * 4 * (r : ℝ) ^ 2 <
          ∑ j ∈ box (x+1-r) (x+r) (y+1-r) (y+r), (mass w h ps j : ℝ)) :
    ENNReal.ofReal t ≤ weakTypeConstant 2 := by
  apply weak_of_best
  refine le_antisymm (best_le_one t) ?_
  by_contra! hlt
  let b := 4 * (w + h)
  have hb : 0 < b := by unfold b; omega
  have hp : 0 < 1 - best t := sub_pos.2 hlt
  obtain ⟨N, hN⟩ := exists_int_gt (max (2 * (b : ℝ)) (4 * b / (1 - best t)))
  obtain ⟨hn, hbig⟩ := max_lt_iff.mp hN
  have hn' : 2 * b < N := by exact_mod_cast hn
  have hn0 : 0 < N := by omega
  let L := w * h * N
  have hL : 0 < L := mul_pos (mul_pos hw hh) hn0
  have h2b : 2 * b ≤ L :=
    hn'.le.trans (le_mul_of_one_le_left hn0.le (show 1 ≤ w * h from mul_pos hw hh))
  let cells := box 0 L 0 L
  let interior := box b (L-b) b (L-b)
  let a (i : ℤ × ℤ) := (mass w h ps i : ℝ)
  have hci : ∀ i ∈ cells, 0 ≤ i.1 ∧ i.1 < L ∧ 0 ≤ i.2 ∧ i.2 < L := by
    simp [cells, and_assoc]
  have hi : interior ⊆ cells := by
    intro i h
    rw [mem_box] at h ⊢
    omega
  have ha (i : ℤ × ℤ) (_ : i ∈ cells) : 0 ≤ a i := by
    unfold a
    exact_mod_cast mass_nonneg hv i
  have hdef : (∑ i ∈ cells, a i) + (N : ℝ) * L ≤ (L : ℝ) ^ 2 :=
    periodic_deficit hw hh hv hc hn0 rfl
  have hmass : ∑ i ∈ cells, a i ≤ (L : ℝ) ^ 2 :=
    (le_add_of_nonneg_right (by positivity)).trans hdef
  have hpatch := assembly_le ht L hL cells interior a hci hi ha hmass fun i hit ↦ by
    rcases hwin i.1 i.2 with hbg | ⟨r, hr, hrb, hgood⟩
    · left
      unfold a
      exact_mod_cast hbg
    · right
      change r ≤ b at hrb
      refine ⟨r, box (i.1+1-r) (i.1+r) (i.2+1-r) (i.2+r), hr, ?_, ?_, hgood⟩
      · intro j hj
        rw [mem_box] at hit hj ⊢
        omega
      · intro j hj
        rw [mem_box] at hj
        omega
  have hcount := count_background cells interior a hi ha
  have hbd : (L : ℝ) ^ 2 - interior.card ≤ 4 * (b : ℝ) * L := boundary_area h2b
  have hforce : 4 * (b : ℝ) * L < (N : ℝ) * (1 - best t) * L :=
    mul_lt_mul_of_pos_right ((div_lt_iff₀ hp).mp hbig) (by exact_mod_cast hL)
  have hbgn := mul_le_mul_of_nonneg_right (hcount.trans (le_sub_iff_add_le.mpr hdef)) hp.le
  linarith

end CenteredMaximal.Recursive
