module

public import SquarePacking.HypercubePacking.CommonBall.Rows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The compensating column

If two opposite-sign entries have absolute sum above 25/19, orthogonality
forces a column with a large same-sign pair. The two size ranges below
give different amounts of slack in that column.
-/

@[expose] public section
noncomputable section

open Finset

namespace SquarePacking.HypercubePacking.CommonBall

variable {d : ℕ}

namespace Frame

variable (U : Frame d)

/-- The largest sum of magnitudes with opposite signs is at most `R`. -/
def SpanLE (y : Fin d) (R : ℝ) : Prop :=
  ∀ i k, U.a i y * U.a k y < 0 → |U.a i y| + |U.a k y| ≤ R

/-- Properties of the column used to cancel the excess in column `y`. -/
structure Companion (i k y z : Fin d) : Prop where
  ne : y ≠ z
  first : 0.666 < |U.a i z|
  other : ∀ l, l ≠ i → l ≠ k → |U.a l z| ≤ 0.404
  small : ∀ l, |U.a l z| ≤ 0.918
  tails : U.tail i y z ≤ 0.327 ∧ U.tail k y z ≤ 0.327
  same : 0 < U.a i z * U.a k z
  gain : ∃ R : ℝ, 1 ≤ R ∧ R ≤ 25 / 19 ∧ U.SpanLE z R ∧
    ∀ a b m : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ m → m ≤ a * |U.a i y| → m ≤ b * |U.a k y| →
      0.099 * m ≤ (25 / 19 - R) * (a * |U.a i z| + b * |U.a k z|)

private theorem span_of_peak {i k z : Fin d} {R : ℝ} (hs : 0 < U.a i z * U.a k z)
    (h : ∀ l j, l ≠ i → l ≠ k → |U.a l z| + |U.a j z| ≤ R) : U.SpanLE z R := by
  intro l j hlj
  by_cases hl : l = i ∨ l = k
  · by_cases hj : j = i ∨ j = k
    · rcases hl with hl | hl <;> rcases hj with hj | hj <;> rw [hl, hj] at hlj <;>
        nlinarith only [hlj, hs, sq_nonneg (U.a i z), sq_nonneg (U.a k z)]
    · rw [add_comm]
      exact h _ _ (not_or.mp hj).1 (not_or.mp hj).2
  · exact h _ _ (not_or.mp hl).1 (not_or.mp hl).2

private theorem dot_tail {i k y z : Fin d} (hik : i ≠ k) (hyz : y ≠ z)
    (hopp : U.a i y * U.a k y < 0) :
    |U.a i y| * |U.a k y| ≤ U.a i z * U.a k z + U.tail i y z * U.tail k y z := by
  have h := U.rows hik
  rw [split_sum _ hyz] at h
  have he := sum_le_sum (s := (univ.erase y).erase z) fun j hj => calc
    U.a i j * U.a k j ≤ |U.a i j| * |U.a k j| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ U.tail i y z * |U.a k j| := mul_le_mul_of_nonneg_right
      (U.le_tail i (mem_erase.mp (mem_erase.mp hj).2).1 (mem_erase.mp hj).1) (abs_nonneg _)
  rw [← mul_sum] at he
  rw [← abs_mul, abs_of_neg hopp]
  unfold tail at *
  linarith only [h, he]

private theorem same_peak {i k y z w : Fin d} (hik : i ≠ k) (hyz : y ≠ z) (hyw : y ≠ w)
    (hopp : U.a i y * U.a k y < 0)
    (hprod : 0.365 < |U.a i y| * |U.a k y|)
    (hpair : 0.865 < |U.a i y| ^ 2 + |U.a k y| ^ 2)
    (hw : 0.421 < |U.a k w|) (hti : U.tail i y z ≤ 0.236) (htk : U.tail k y w ≤ 0.219) : z = w := by
  by_contra hzw
  have hd := U.rows hik
  rw [split_sum _ hyz] at hd
  have ha : U.a i z * U.a k z ≤ |U.a i z| * 0.219 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((U.le_tail k hyz.symm hzw).trans htk) (abs_nonneg _)
  have he := sum_le_sum (s := (univ.erase y).erase z) fun j hj => calc
    U.a i j * U.a k j ≤ |U.a i j| * |U.a k j| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ |U.a i j| * |U.a k w| := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      by_cases h : j = w
      · exact le_of_eq (congrArg (fun l => |U.a k l|) h)
      · exact ((U.le_tail k (mem_erase.mp (mem_erase.mp hj).2).1 h).trans htk).trans
          (by linarith only [hw])
  rw [← sum_mul] at he
  have hb := mul_le_mul_of_nonneg_right hti (abs_nonneg (U.a k w))
  unfold tail at hb
  rw [← abs_mul, abs_of_neg hopp] at hprod
  have hg : 0.365 < |U.a i z| * 0.219 + 0.236 * |U.a k w| := by
    linarith only [hd, he, hb, ha, hprod]
  have hs : |U.a i z| ^ 2 + |U.a k w| ^ 2 ≤ 2 - 0.865 := by
    linarith only [hpair, (U.row_sq i hyz).1, (U.row_sq k hyw).1]
  nlinarith only [hs, hg, sq_nonneg (0.236 * |U.a i z| - 0.219 * |U.a k w|),
    sq_nonneg (|U.a i z| * 0.219 + 0.236 * |U.a k w| - 0.365)]

private theorem small_entries {i k y z : Fin d} (hyz : y ≠ z)
    (hti : 0.398 < |U.a i y|) (htu : |U.a i y| ≤ |U.a k y|)
    (ho : ∀ l, l ≠ i → l ≠ k → |U.a l z| ≤ 0.404) :
    ∀ l, |U.a l z| ≤ 0.918 := by
  intro l
  by_cases hi : l = i
  · subst l; nlinarith only [hti, (U.row_sq i hyz).1]
  by_cases hk : l = k
  · subst l; nlinarith only [hti.trans_le htu, (U.row_sq k hyz).1]
  linarith only [ho l hi hk]

private theorem caseA {i k y z : Fin d} (hik : i ≠ k) (hyz : y ≠ z)
    (hopp : U.a i y * U.a k y < 0) (htu : |U.a i y| ≤ |U.a k y|)
    (hbig : 25 / 19 < |U.a i y| + |U.a k y|) (hu : |U.a k y| ≤ 0.88)
    (hti : U.tail i y z ≤ 0.236) : U.Companion i k y z := by
  have hsq := U.pair_sq hik y
  obtain ⟨ht, ht', hu', _, hprod, hpair, _⟩ := pair_bounds (abs_nonneg _) htu hbig hsq
  obtain ⟨w, hyw, htk⟩ := U.second_peak hu' hu
  have hw : 0.421 < |U.a k w| := by
    nlinarith only [abs_nonneg (U.a k w), (U.row_sq k hyw).2,
      pow_le_pow_left₀ (U.tail_nonneg ..) htk 2, pow_le_pow_left₀ (abs_nonneg _) hu 2]
  have hzw := U.same_peak hik hyz hyw hopp hprod hpair hw hti htk
  subst w
  have hr : 0.666 < |U.a i z| := by
    nlinarith only [abs_nonneg (U.a i z), (U.row_sq i hyz).2,
      pow_le_pow_left₀ (U.tail_nonneg ..) hti 2, hsq, mul_self_le_mul_self (abs_nonneg _) htu]
  have hrest (l) (hli : l ≠ i) (hlk : l ≠ k) : |U.a l z| ≤ 0.322 := by
    nlinarith only [U.other_sq hik hli hlk z, hsq, (U.row_sq i hyz).2, (U.row_sq k hyz).2,
      pow_le_pow_left₀ (U.tail_nonneg ..) hti 2, pow_le_pow_left₀ (U.tail_nonneg ..) htk 2]
  have ho (l) (hli : l ≠ i) (hlk : l ≠ k) : |U.a l z| ≤ 0.404 := by
    linarith only [hrest l hli hlk]
  have hs := U.small_entries hyz ht htu ho
  have hsame : 0 < U.a i z * U.a k z := by
    linarith only [U.dot_tail hik hyz hopp, hprod,
      mul_le_mul hti htk (U.tail_nonneg ..) (by norm_num)]
  refine ⟨hyz, hr, ho, hs, ⟨by linarith only [hti], by linarith only [htk]⟩, hsame,
    1.240, by norm_num, by norm_num, U.span_of_peak hsame ?_, ?_⟩
  · intro l j hli hlk
    linarith only [hrest l hli hlk, hs j]
  intro a b m ha hb hm hi hk
  linarith only [hi, hk, hm, mul_le_mul_of_nonneg_left hr.le ha, mul_le_mul_of_nonneg_left hw.le hb,
    mul_le_mul_of_nonneg_left ht'.le ha, mul_le_mul_of_nonneg_left hu hb, ha, hb]

private theorem caseB {i k y z : Fin d} (hik : i ≠ k) (hyz : y ≠ z)
    (hopp : U.a i y * U.a k y < 0) (htu : |U.a i y| ≤ |U.a k y|)
    (hbig : 25 / 19 < |U.a i y| + |U.a k y|) (hu : 0.88 < |U.a k y|)
    (hti : U.tail i y z ≤ 0.236) (hr : 0.860 < |U.a i z|) : U.Companion i k y z := by
  have hsq := U.pair_sq hik y
  obtain ⟨ht, _, _, hu', hprod, _, _⟩ := pair_bounds (abs_nonneg _) htu hbig hsq
  have ht' : |U.a i y| ≤ 0.475 := by nlinarith only [hsq, hu]
  have hr' : |U.a i z| ≤ 0.918 := by nlinarith only [ht, (U.row_sq i hyz).1]
  have hw := U.row_width k hyz
  have hd := U.dot_tail hik hyz hopp
  have hb := mul_le_mul_of_nonneg_right hti (U.tail_nonneg k y z)
  have hsame : 0 < U.a i z * U.a k z := by
    linarith only [hu, hd, hprod, hw, hb, abs_nonneg (U.a k z)]
  have hs : 0.313 < |U.a k z| := by
    have hm := mul_le_mul_of_nonneg_right hr' (abs_nonneg (U.a k z))
    rw [← abs_mul, abs_of_pos hsame] at hm
    linarith only [hm, hu, hd, hprod, hw, hb]
  have ho (l) (hli : l ≠ i) (hlk : l ≠ k) : |U.a l z| ≤ 0.404 := by
    nlinarith only [U.other_sq hik hli hlk z, hr, hs]
  refine ⟨hyz, by linarith only [hr], ho, U.small_entries hyz ht htu ho,
    ⟨by linarith only [hti], by linarith only [hs, hw, hu]⟩, hsame,
    1.264, by norm_num, by norm_num, U.span_of_peak hsame ?_, ?_⟩
  · intro l j hli hlk
    have hj : |U.a j z| ≤ |U.a i z| := by
      by_cases hi : j = i
      · rw [hi]
      by_cases hk : j = k
      · rw [hk]; linarith only [hr, hw, hu, U.tail_nonneg k y z]
      linarith only [hr, ho j hi hk]
    nlinarith only [hj, U.other_sq hik hli hlk z, hr, hs,
      sq_nonneg (|U.a i z| - 0.860), sq_nonneg (|U.a l z| - 0.404)]
  intro a b m ha hb hm hi hk
  linarith only [hi, hk, hm, mul_le_mul_of_nonneg_left hr.le ha, mul_le_mul_of_nonneg_left hs.le hb,
    mul_le_mul_of_nonneg_left ht' ha, mul_le_mul_of_nonneg_left hu'.le hb, ha, hb]

theorem exists_companion {i k y : Fin d} (hik : i ≠ k) (hopp : U.a i y * U.a k y < 0)
    (htu : |U.a i y| ≤ |U.a k y|) (hbig : 25 / 19 < |U.a i y| + |U.a k y|) :
    ∃ z, U.Companion i k y z := by
  have hsq := U.pair_sq hik y
  obtain ⟨ht, ht', _⟩ := pair_bounds (abs_nonneg _) htu hbig hsq
  obtain ⟨z, hyz, hti, hr⟩ := U.first_peak ht ht'
  refine ⟨z, ?_⟩
  rcases le_or_gt |U.a k y| 0.88 with hu | hu
  · exact U.caseA hik hyz hopp htu hbig hu hti
  · exact U.caseB hik hyz hopp htu hbig hu hti (hr (by nlinarith only [hsq, hu]))

end Frame
end SquarePacking.HypercubePacking.CommonBall
