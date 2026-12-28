module

public import SquarePacking.WastedSpace.SharpWaste.Gap.PhasePatch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An additive bound for the phase error on each patch -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

namespace PhasePatch

variable {n : ℕ} {L γ R M e α ε : ℝ} {P : Packing (Fin n) L L} {H : Finset (Fin n)}
    {Q : PhasePatch} {E : Set Point}

/-- A failed waste test is charged at the longer side divided by
the local rigidity threshold, without a lower bound on the shorter side. -/
private theorem waste_price {t X Y U : ℝ} (pt : 0 < t) (px : 0 < X)
    (size : max X Y ≤ R) (nu : 0 ≤ U)
    (bad : t * ε ^ 2 * min X Y / 100 ≤ U) :
    ε ^ 2 * (2 * (X * Y)) ≤ 200 * R / t * U := by
  have eq : X * Y = min X Y * max X Y := by
    rcases le_total X Y with h|h
    · rw [min_eq_left h,max_eq_right h]
    rw [min_eq_right h,max_eq_left h,mul_comm]
  have pos : 0 < max X Y := px.trans_le (le_max_left ..)
  calc
    _ = 200 * max X Y / t * (t * ε ^ 2 * min X Y / 100) := by rw [eq]; field_simp; ring
    _ ≤ 200 * max X Y / t * U := mul_le_mul_of_nonneg_left bad (by positivity)
    _ ≤ _ := by gcongr

/-- Absorb the price of an exceptional rectangle as a linear cost.
The estimate is suitable for summing before taking any limits. -/
theorem Fits.price (f : Q.Fits L γ R (M / e)) (hl : 0 ≤ L)
    (pos : 0 < |γ|) (angle : |γ| ≤ 1 / 20)
    (high : ∀ i ∈ H, (P.tile i).signedAngle = γ)
    (low : ∀ i ∉ H, (P.tile i).inclination ≤ |γ| / 2)
    (me : MeasurableSet E) (fe : volume E ≠ ∞)
    (pm : 0 < M) (pe : 0 < e) (tol : 0 < ε) (tiny : ε ≤ 1 / 32)
    (small : α ≤ 2 * ε ^ 4) (shift : halfHeight γ ≤ M / e)
    (flat : ∀ z ∈ Q.outer, z ∉ E → horizontalFlat P.pinwheelCompletion M e α z) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ε ^ 2 * (∫ z in Q.target, affineError P.tile (highFrame γ) w z) ≤
      16485 * ε ^ 3 * volume.real Q.outer + 2 * (volume.real (offHigh P.tile H Q.outer) +
        volume.real E) + 200 * R / lineThreshold γ * volume.real (Q.holes P) := by
  have pt := threshold_pos pos
  have pr := f.width.trans_le ((le_max_left ..).trans f.size)
  have trivial := mul_le_mul_of_nonneg_left (f.trivial P) (sq_nonneg ε)
  by_cases waste : volume.real (Q.holes P) ≤
      lineThreshold γ * ε ^ 2 * min (Q.b - Q.a) (Q.u - Q.l) / 100
  · by_cases few : volume.real (offHigh P.tile H (Q.middle γ)) +
        (ε ^ 3 * volume.real Q.outer + volume.real E) ≤ ε ^ 2 * (Q.b - Q.a) * (Q.u - Q.l)
    · have pay := (f.waste hl P).trans (show volume (Q.holes P) ≤ _ from
        (ENNReal.ofReal_toReal (measure_ne_top_of_subset inter_subset_left f.finite :
          volume (Q.holes P) ≠ ∞)).symm.le.trans (ENNReal.ofReal_le_ofReal waste))
      obtain ⟨w,unit,mean⟩ := physical_lock hl pos angle high low f.measurable f.finite me fe
        pm pe tol tiny (δ := ε ^ 3) (by positivity) (by linarith) shift f.width f.tall
        f.cover flat pay few
      refine ⟨w,unit,?_⟩
      apply (mul_le_mul_of_nonneg_left ((f.restrict P w).trans mean) (sq_nonneg ε)).trans
      apply le_add_of_le_of_nonneg _ (by positivity)
      apply le_add_of_le_of_nonneg _ (by positivity)
      rw [show ε ^ 2 * (16483 * ε * ((Q.b - Q.a) * (Q.u - Q.l))) =
        16483 * ε ^ 3 * ((Q.b - Q.a) * (Q.u - Q.l)) by ring]
      apply (mul_le_mul_of_nonneg_left f.area (by positivity : 0 ≤ 16483 * ε ^ 3)).trans
      gcongr
      norm_num
    refine ⟨1,norm_one,?_⟩
    apply le_add_of_le_of_nonneg _ (by positivity)
    linarith only [trivial,le_of_not_ge few,f.nonHigh P H,
      show 0 ≤ ε ^ 3 * volume.real Q.outer by positivity]
  refine ⟨1,norm_one,?_⟩
  apply le_add_of_nonneg_of_le (by positivity)
  exact trivial.trans (waste_price pt f.width f.size measureReal_nonneg (le_of_not_ge waste))

end PhasePatch

end SquarePacking.WastedSpace.SharpWaste.Gap
