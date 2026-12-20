module

public import SquarePacking.WastedSpace.TiltScales.Exceptional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Signed energy for a cutoff on arbitrary packings
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.TiltScales

open GridTile OrientationThreshold

variable {n k : ℕ} {L r t : ℝ}

open Classical in
/-- Angular energy on tiles displaced from both grid lines, with a weight
that may discard large inclinations. -/
def exceptionalEnergy (P : Packing (Fin n) L L) (w : Fin n → ℝ) : ℝ :=
  ∑ i, if nearGridLine (P.tile i) then 0 else w i * (P.tile i).inclination ^ 2

theorem exceptionalEnergy_nonneg (P : Packing (Fin n) L L) {w : Fin n → ℝ}
    (nn : ∀ i, 0 ≤ w i) : 0 ≤ exceptionalEnergy P w :=
  Finset.sum_nonneg fun i _ => by split <;> [exact le_rfl; exact mul_nonneg (nn i) (sq_nonneg _)]

theorem exceptionalEnergy_le (P : Packing (Fin n) L L) {w : Fin n → ℝ}
    (nn : ∀ i, 0 ≤ w i) : exceptionalEnergy P w ≤ cutoffEnergy P w := by
  apply Finset.sum_le_sum
  intro i _
  split
  · exact mul_nonneg (nn i) (sq_nonneg _)
  · exact le_rfl

theorem exceptionalEnergy_count (P : Packing (Fin n) L L) {w : Fin n → ℝ}
    (upper : ∀ i, w i ≤ 1) (supp : ∀ i, t < (P.tile i).inclination → w i = 0) :
    exceptionalEnergy P w ≤ ((exceptionalTiles P t).card : ℝ) * t ^ 2 := by
  classical
  rw [← nsmul_eq_mul, ← Finset.sum_const, exceptionalTiles, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : (P.tile i).inclination ≤ t
  · by_cases near : nearGridLine (P.tile i)
    · simp [near]
    · simp only [near, hi, not_false_eq_true, and_self, ite_true, ite_false]
      exact (mul_le_of_le_one_left (sq_nonneg _) (upper i)).trans
        (pow_le_pow_left₀ (P.tile i).inclination_nonneg hi 2)
  · simp [hi, supp i (lt_of_not_ge hi)]

/-- The axial comparison loses only the discarded angular energy. -/
theorem angularEnergy_le (P : Packing (Fin n) (k + r) (k + r)) (hr : 0 ≤ r)
    (hr' : r ≤ 3 / 25) (ht : t ≤ 1 / 100) {w : Fin n → ℝ}
    (upper : ∀ i, w i ≤ 1) (supp : ∀ i, t < (P.tile i).inclination → w i = 0) :
    P.angularEnergy ≤ 40 * P.waste + 41 * exceptionalEnergy P w +
      82 * (P.angularEnergy - cutoffEnergy P w) := by
  classical
  have ax := cutoffEnergy_le_waste_add_exceptionalEnergy P hr hr' ht w upper supp
  have le : (∑ i ∈ exceptionalTiles P t, (P.tile i).inclination ^ 2) ≤
      exceptionalEnergy P w + (P.angularEnergy - cutoffEnergy P w) := by
    rw [exceptionalTiles, Finset.sum_filter, exceptionalEnergy, Packing.angularEnergy,
      cutoffEnergy, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have b := mul_le_of_le_one_left (sq_nonneg (P.tile i).inclination) (upper i)
    by_cases near : nearGridLine (P.tile i)
    · simp only [near, not_true_eq_false, and_false, ite_false, ite_true, zero_add]
      exact sub_nonneg.mpr b
    simp only [near, ite_false, not_false_eq_true, and_true]
    split <;> linarith only [sq_nonneg (P.tile i).inclination]
  linarith only [le, ax]

open Classical in
def retainedOffEnergy (P : Packing (Fin n) L L) (w : Fin n → ℝ) : ℝ :=
  ∑ i, if offGridCenter (P.tile i) then w i * (P.tile i).inclination ^ 2 else 0

theorem retainedOffEnergy_nonneg (P : Packing (Fin n) L L) {w : Fin n → ℝ}
    (nn : ∀ i, 0 ≤ w i) : 0 ≤ retainedOffEnergy P w :=
  Finset.sum_nonneg fun i _ => by split <;> [exact mul_nonneg (nn i) (sq_nonneg _); exact le_rfl]

theorem offEnergy_le (P : Packing (Fin n) L L) {w : Fin n → ℝ}
    (upper : ∀ i, w i ≤ 1) :
    offEnergy P ≤ retainedOffEnergy P w + (P.angularEnergy - cutoffEnergy P w) := by
  classical
  rw [offEnergy, Finset.sum_filter, retainedOffEnergy, Packing.angularEnergy, cutoffEnergy,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  split <;> linarith only [mul_le_of_le_one_left (sq_nonneg (P.tile i).inclination) (upper i)]

/-- The same cutoff controls both the gain over the grid and the
energy on tiles with at least one far coordinate. -/
theorem signed_cutoff :
    ∃ K₀ η : ℝ, AboveInt.slitThresholdConst ≤ K₀ ∧ 0 < η ∧
      ∀ {K r : ℝ}, K₀ ≤ K → 0 < r → r ≤ η →
      (2 * K + AboveInt.slitThresholdConst) * r ≤ retentionThreshold →
      ∀ {k n : ℕ} (P : Packing (Fin n) (k + r) (k + r)),
      let w := fun i => gridCutoff K r (P.tile i)
      (n : ℝ) - (k : ℝ) ^ 2 + AboveInt.nonSlitWaste P r / 4 +
        r * retainedOffEnergy P w ≤
        809 * r * exceptionalEnergy P w := by
  classical
  obtain ⟨K₀, η, hb, hη, grid⟩ := exists_gridCutoff_balance
  obtain ⟨p, hp, per, h₀, h₁, hz, hm⟩ := exists_axial_profile
  refine ⟨K₀, min η retentionThreshold, hb,
    lt_min hη (by norm_num [retentionThreshold]), ?_⟩
  intro K r hk hr small cap k n P w
  obtain ⟨he, ht⟩ := le_min_iff.mp small
  have hB : 0 < AboveInt.slitThresholdConst := by norm_num [AboveInt.slitThresholdConst]
  have hK := hB.trans_le (hb.trans hk)
  refine (add_le_add (grid hk hr he P hp per h₀ h₁) le_rfl).trans ?_
  rw [retainedOffEnergy, Finset.mul_sum,
    ← Finset.sum_add_distrib, exceptionalEnergy, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hw := gridCutoff_mem K r (P.tile i)
  have nn := mul_nonneg hr.le (sq_nonneg (P.tile i).inclination)
  by_cases small : (P.tile i).inclination ≤ (2 * K + AboveInt.slitThresholdConst) * r
  · by_cases near : nearGridLine (P.tile i)
    · obtain ⟨weak, strict⟩ := gridTest_signed_margin hr ht hp per h₀ h₁ hz hm
        (P.tile i) (small.trans cap) near
      simp only [near, ite_true, mul_zero, w]
      split
      · rename_i far
        linarith only [mul_le_mul_of_nonneg_left (strict far) hw.1]
      · linarith only [mul_le_mul_of_nonneg_left weak hw.1,
          mul_le_of_le_one_left nn hw.2]
    · have deficit := gridTest_deficit_le (P.tile i) hr.le
        (ht.trans (by norm_num [retentionThreshold])) hp per h₀ h₁
      simp only [near, ite_false, w]
      split <;> linarith only [mul_le_mul_of_nonneg_left deficit hw.1, mul_nonneg hw.1 nn]
  · simp [w, gridCutoff_zero hK hr _ (lt_of_not_ge small)]

end SquarePacking.WastedSpace.TiltScales
