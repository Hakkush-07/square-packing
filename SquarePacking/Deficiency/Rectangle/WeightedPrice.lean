module

public import SquarePacking.Deficiency.StripCover.Assembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Keeping the tilt weight in the projection loss

The same tile is read at the two faces. Multiply the difference of
inclinations by the sum before adding the rows of a stack. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.Rectangle

open StripCover

open Ordered Window

namespace Wide

variable {n N : ℕ}

private theorem projection (S : Stack) (W : Window N) (X z A e H : ℝ)
    (ht : ∀ x, W.weight x ≤ H) (ne : 0 ≤ e)
    (cap : ∀ j ≤ N, (S.tile j).inclination ≤ |A| + e) :
    2 * (S.trace W X (-1) z - S.trace W (X + 1) 1 z) ≤
      A ^ 2 + e * (|A| + H * S.slopes N) := by
  have mass := W.mass _ ⟨Int.fract_nonneg z, Int.fract_lt_one z⟩
  change (∑ j ∈ Finset.range N, W.weight (label z j)) = 1 at mass
  have nh := (W.positive 0).trans (ht _)
  unfold Stack.trace
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range N, (W.weight (label z j) * (A ^ 2 + e * |A|) +
        e * H * |slope (S.atCut z j)|) := by
      refine Finset.sum_le_sum fun j hj => ?_
      let q := S.atCut z j
      have step : q.signedAngle ^ 2 ≤ A ^ 2 + e * |A| + e * |slope q| := by
        have b := mul_le_mul_of_nonneg_right (show q.inclination - |A| ≤ e by
          linarith only [show q.inclination ≤ |A| + e from cap _ (S.index_le hj z)])
          (add_nonneg q.inclination_nonneg (abs_nonneg A))
        rw [← sq_abs q.signedAngle, q.abs_signedAngle]
        linarith only [b, sq_abs A, mul_le_mul_of_nonneg_left (inclination_le_slope q) ne]
      rw [← mul_sub, mul_left_comm]
      apply le_trans (b := W.weight (label z j) * (A ^ 2 + e * |A| + e * |slope q|))
      · apply mul_le_mul_of_nonneg_left _ (W.positive _)
        change 2 * ((faceX q (-1) - X + saw z S.phase * slope q) -
          (faceX q 1 - (X + 1) + saw z S.phase * slope q)) ≤ _
        unfold faceX
        linarith only [step, Real.one_sub_sq_div_two_le_cos (x := q.signedAngle)]
      rw [mul_add]
      exact add_le_add le_rfl ((mul_left_comm _ e _).le.trans
        ((mul_assoc ..).symm.le.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (ht _) ne) (abs_nonneg _))))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, mass, one_mul, ← Finset.mul_sum]
      have b := S.sum_atCut z N (fun q => |slope q|) (fun _ => abs_nonneg _)
      unfold Stack.slopes
      linarith only [mul_le_mul_of_nonneg_left b (mul_nonneg ne nh)]

theorem price (L : Layout n N) (W : Window N) {H t d : ℝ} (ht : ∀ x, W.weight x ≤ H)
    (nt : 0 ≤ t) (nd : 0 ≤ d) (sd : d ≤ 1) (pay : 6 * (W.rate * L.B) ≤ d * t) :
    (1 - d) * totalPrice (L.arc W) t n ≤ energy (L.arc W) n +
      2 * (H * L.B) * (∑ i ∈ Finset.range n, L.err W i) + 4 * (L.scan W ht).trimming := by
  let G := L.scan W ht
  apply G.price_of_across _ nt nd sd pay
  intro z
  have first : (G.S 0).trace G.W (0 : ℕ) 1 z = 0 := by simpa using G.left z
  unfold Scan.difference
  rw [Scan.telescope (fun i => (G.S (i + 1)).trace G.W i (-1) z)
    (fun i => (G.S i).trace G.W i 1 z) first (G.right z),
    Finset.mul_sum, energy, Nat.Ico_zero_eq_range, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have lt := Finset.mem_range.mp hi
  rw [Nat.cast_add, Nat.cast_one]
  apply (projection _ W i z _ _ _ ht (L.err_nn W lt) (G.cap i lt)).trans
  apply add_le_add le_rfl
  rw [mul_comm (2 * _)]
  apply mul_le_mul_of_nonneg_left _ (L.err_nn W lt)
  have b := mul_le_mul_of_nonneg_left (L.slopes_le (i + 1) (by omega))
    ((W.positive 0).trans (ht 0))
  change _ + H * (L.stack (i + 1)).slopes N ≤ _
  linarith only [b, L.max_tilt W ht lt]

end Wide

end SquarePacking.Deficiency.Rectangle
