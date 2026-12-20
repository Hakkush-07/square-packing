module

public import SquarePacking.WastedSpace.BoundedTilt.Prediction
public import SquarePacking.Fourier.DiagonalEstimate
public import SquarePacking.WastedSpace.BoundaryCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Energy and boundary defect under a uniform tilt bound
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.BoundedTilt

private theorem full_weight {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (h : x ≤ t) :
    saturationBump (x / t) = 1 := by
  apply saturationBump.one_of_mem_closedBall
  change dist _ 0 ≤ 1
  rwa [Real.dist_0_eq_abs, abs_of_nonneg (div_nonneg hx ht.le), div_le_one ht]

/-- The angular energy of a packing with inclinations at most t is bounded
by a constant times E + t E². There is no restriction on the number of angles. -/
theorem exists_energy_bound :
    ∃ B > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      1 ≤ L → ∀ {t : ℝ}, 0 < t → t ≤ δ → (∀ i, (P.tile i).inclination ≤ t) →
      P.angularEnergy ≤ B * (P.waste + t * P.waste ^ 2) := by
  obtain ⟨C,hC,estimate⟩ := exists_diagonal_estimate 4 (by norm_num)
  obtain ⟨A,hA,δ,hδ,predict⟩ := exists_prediction
  obtain ⟨N,hN,coarse⟩ := exists_realPacking_angularEnergy_bound.{0}
  refine ⟨2 * C + 12 * A + N, by positivity, min δ (min (1/16) (slopeCutoffAngle/2)),
    lt_min hδ (lt_min (by norm_num) (half_pos slopeCutoffAngle_pos)), ?_⟩
  intro L n P hL t ht hδt cap
  have hl := zero_le_one.trans hL
  have he := P.waste_nonneg hl hl
  have ha : 0 ≤ P.angularEnergy := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have htE : 0 ≤ t * P.waste ^ 2 := by positivity
  by_cases big : 1 ≤ P.waste
  · have pos := zero_lt_one.trans_le big
    obtain ⟨hδ',h⟩ := le_min_iff.mp hδt
    obtain ⟨h16,hc⟩ := le_min_iff.mp h
    have same (i) : saturationBump ((P.tile i).inclination / 1) =
        saturationBump ((P.tile i).inclination / t) := by
      have hi := (P.tile i).inclination_nonneg
      rw [full_weight hi ht (cap i),full_weight hi one_pos ((cap i).trans (by linarith))]
    have full : P.smallAngleEnergy t = P.angularEnergy := by
      unfold Packing.smallAngleEnergy Packing.angularEnergy
      exact Finset.sum_congr rfl fun i _ => ite_eq_left (cap i)
    have q := estimate P hL hL big ht le_rfl h16 (by linarith) (by linarith)
      one_pos le_rfl same (U := A*t) (V := P.angularEnergy / P.waste ^ 2 / 16 + A*t)
      (by positivity) (by positivity) (predict P hl pos ht hδ' cap)
    rw [full, div_one] at q
    have absorb : 2 * (P.angularEnergy / P.waste ^ 2 / 16 + A*t + 2 * (A*t)) * P.waste ^ 2 =
        P.angularEnergy / 8 + 6 * A * (t * P.waste ^ 2) := by field_simp; ring
    rw [absorb] at q
    linarith only [q, ha, mul_nonneg hA.le he, mul_nonneg hN.le (add_nonneg he htE)]
  · apply (coarse (Fin n) P hl hl).trans
    calc
      _ ≤ N * (P.waste + t * P.waste ^ 2) := by gcongr; nlinarith
      _ ≤ _ := by gcongr; linarith


/-- Compare the boundary defect with the energy at a fixed transport scale. -/
theorem exists_defect_bound :
    ∃ B > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      1 ≤ L → ∀ {t : ℝ}, 0 < t → t ≤ δ → (∀ i, (P.tile i).inclination ≤ t) →
      L * integerDistance L ≤ B * (P.waste + t * P.waste ^ 2) := by
  obtain ⟨A,hA,δ,hδ,energy⟩ := exists_energy_bound
  obtain ⟨C,K,u,hC,_,hu,cost⟩ := exists_boundaryPhaseCost
  refine ⟨C * (2/u + 1 + A), by positivity, δ, hδ, ?_⟩
  intro L n P hL t ht hd cap
  have hl := zero_lt_one.trans_le hL
  have he := P.waste_nonneg hl.le hl.le
  obtain ⟨lo,hi⟩ := boundaryPhaseDefect_bounds L
  have d : integerDistance L ≤ boundaryPhaseDefect L := by
    linarith [show 0 ≤ integerDistance L from abs_nonneg _]
  have e := (P.smallAngleEnergy_le (K*u)).trans (energy P hL ht hd cap)
  apply (mul_le_mul_of_nonneg_left d hl.le).trans
  apply (cost hl hl P u hu le_rfl).1.trans
  calc
    _ ≤ C * (2 * P.waste / u + P.waste + A * (P.waste + t * P.waste ^ 2)) := by gcongr
    _ ≤ _ := by
      rw [mul_assoc C]
      apply mul_le_mul_of_nonneg_left _ hC.le
      rw [show 2 * P.waste / u = 2/u * P.waste by ring]
      linarith only [show 0 ≤ (2/u + 1) * (t * P.waste ^ 2) by positivity]

end SquarePacking.WastedSpace.BoundedTilt
