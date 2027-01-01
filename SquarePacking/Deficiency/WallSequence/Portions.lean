module

public import SquarePacking.Deficiency.WallSequence.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The shares paid by any subrectangle of a wall -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WastedSpace.SharpWaste
open Filter Spans WallAllocation LocalEstimates Sampling WallPrice
open WallEndpoints (left right)

variable {c A T K : ℝ} {p : ℕ → Board c} {i : Fin 4} {l b : ℝ≥0∞} {h : ℕ → ℝ≥0∞}
    {m n t : ℕ} {u v : Fin m → Option (Fin n)}

open PhysicalWindows Charging

namespace Board

variable (q : Board c)

theorem finite_long (d : TransportDirection) :
    longitudinal (q.tubes d) (q.jobs d) (q.E ^ (1 / 8 : ℝ)) (q.E ^ (-5 / 6 : ℝ))
      (q.E ^ (-1 / 2 : ℝ)) ≠ ∞ := by
  have cost := q.area 0 (Nat.zero_le _)
  dsimp only [budget] at cost
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr q.positive).ne' ENNReal.ofReal_ne_top,
    two_mul] at cost
  have finite := ne_top_of_le_ne_top (by finiteness) cost
  rw [ENNReal.add_ne_top, ENNReal.add_ne_top] at finite
  have pair := finite.1.1
  unfold longitudinal at pair
  rw [Fintype.sum_sum_type, ENNReal.add_ne_top] at pair
  cases d
  · exact pair.1
  · exact pair.2

theorem portion {j : ℕ} (cheap : q.highCost j i ≤ 5) {x z : ℝ} {G J : Set ℝ}
    (times : Icc x z ⊆ Icc (-5 : ℝ) (q.k + 5))
    (small : G ⊆ half q.height (far i)) (wide : J ⊆ half q.height (far i)) :
    WallPeaks.high (q.tubes (direction i)) (q.jobs (direction i)) (q.E ^ (1 / 8 : ℝ))
      (q.E ^ (-1 / 2 : ℝ)) x z G ≤ ENNReal.ofReal (5 * q.E) ∧
    (∫⁻ a in Icc x z ×ˢ J, q.responseAt i j a) ≤ ENNReal.ofReal (5 * (q.shift j * q.E)) := by
  have pe := q.positive
  have ph := div_pos (pow_pos (step_pos j) 4) q.d_pos
  unfold Board.d at ph
  rw [q.high_eq] at cheap
  dsimp only [remainder] at cheap
  rw [two_mul, two_mul] at cheap
  have a := le_trans le_self_add (le_trans le_self_add cheap)
  have b := le_trans le_add_self cheap
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr pe).ne' ENNReal.ofReal_ne_top] at a
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (mul_pos ph pe)).ne' ENNReal.ofReal_ne_top] at b
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5), ENNReal.ofReal_ofNat]
  constructor
  · refine le_trans ?_ a
    rw [WallPeaks.high_sum, WallPeaks.high_sum]
    exact Finset.sum_le_sum fun r _ => mul_le_mul'
      (measure_mono (inter_subset_inter small Subset.rfl)) (eVariationOn.mono _ times)
  · exact (lintegral_mono_set (prod_mono times wide)).trans (le_trans le_self_add b)

theorem flow {F : ℝ} (pf : 0 < F)
    (cost : ∀ {n : ℕ} {L δ : ℝ} (P : Packing (Fin n) L L),
      0 ≤ L → 0 < δ → δ ≤ Real.pi / 8 → ∀ d : TransportDirection,
        (∫⁻ t, lineFlux (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) t) ≤
          ENNReal.ofReal (F * P.waste)) (j : ℕ) (d : TransportDirection) :
    WallReturn.flux q.F d (q.shift j) ≤ ENNReal.ofReal (q.shift j * (F * q.E)) := by
  have ph : 0 < q.shift j := div_pos (pow_pos (step_pos j) 4) q.d_pos
  rw [WallReturn.flux, abs_of_pos ph]
  exact Price.times ph.le le_rfl
    ((cost q.P (Nat.cast_nonneg _) (Real.rpow_pos_of_pos q.positive _) q.angle_le d).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left q.waste pf.le)))

end Board

end SquarePacking.Deficiency.WallSequence
