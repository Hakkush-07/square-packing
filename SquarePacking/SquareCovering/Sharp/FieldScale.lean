module

public import SquarePacking.SquareCovering.Sharp.WidthLoss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rescaling the short field and the two grid approximations -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste
open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

def fieldFactor (C R N T : ℝ) :=
  18 * C * (diskArea 200).toReal * 20 + T * (R * 20 / 3 + 75 * (diskArea 200).toReal * 20 / N)

def straightFactor (B V : ℝ) := 80 * B * (diskArea 200).toReal + 400 * V

variable {x X E C R N T w l B V : ℝ}

theorem field_bound (ox : 1 ≤ x) (px : 0 < X) (ne : 0 ≤ E) (ce : E ≤ 20 * X)
    (pc : 0 < C) (pr : 0 < R) (pn : 0 < N) (pt : 0 < T)
    (small : fieldFactor C R N T * x ^ 40 ≤ (w * l) * x ^ 48) :
    fieldLoss C (x ^ 8) E T (1 / x ^ 24) N R ≤ ENNReal.ofReal (w * (l * x ^ 48) * X) := by
  have hx : 0 < x := by linarith
  unfold fieldLoss
  simp (disch := positivity) only [← ENNReal.ofReal_mul,
    ← ENNReal.ofReal_add]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans (b := (6 * x ^ 8 + 12) * C * ((diskArea 200).toReal * (20 * X)) +
    T * (1 / x ^ 24) * (R * (20 * X) / (3 * x ^ 8 * (1 / x ^ 24) ^ 3) +
      75 * ((diskArea 200).toReal * (20 * X)) / (N * (1 / x ^ 24))))
  · gcongr
  have a : 6 * x ^ 8 + 12 ≤ 18 * x ^ 40 := by
    linarith [one_le_pow₀ (n := 40) ox, power_mono ox (by decide : 8 ≤ 40)]
  apply le_trans (b := 18 * x ^ 40 * C * ((diskArea 200).toReal * (20 * X)) +
    T * (R * 20 / 3 * x ^ 40 * X + 75 * (diskArea 200).toReal * 20 / N * X))
  · apply add_le_add
    · gcongr
    · exact le_of_eq (by field_simp)
  apply le_trans (b := fieldFactor C R N T * x ^ 40 * X)
  · unfold fieldFactor
    linarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 40) ox)
      (show 0 ≤ T * (75 * (diskArea 200).toReal * 20 / N) * X by positivity)]
  exact (mul_le_mul_of_nonneg_right small px.le).trans_eq (by ring)

theorem grid_bounds (ox : 1 ≤ x) (sx : x ^ 36 ≤ X) (ne : 0 ≤ E) (ce : E ≤ 20 * X)
    (pb : 0 < B) (pv : 0 < V) (small : 80 * B * (diskArea 200).toReal * x ^ 8 ≤ w * l * x ^ 48) :
    let cost := (2 * x ^ 8 + 2) * B * ((diskArea 200).toReal * E)
    ENNReal.ofReal cost ≤ ENNReal.ofReal (w * (l * x ^ 48) * X) ∧
    ENNReal.ofReal cost + ENNReal.ofReal (V * E ^ 2) ≤
      ENNReal.ofReal (straightFactor B V * X ^ 2) := by
  intro cost
  have hx : 0 < x := by linarith
  have px := (pow_pos hx 36).trans_le sx
  have h : 2 * x ^ 8 + 2 ≤ 4 * x ^ 8 := by linarith [one_le_pow₀ (n := 8) ox]
  have bound : cost ≤ 80 * B * (diskArea 200).toReal * x ^ 8 * X := by
    unfold cost
    apply le_trans (b := 4 * x ^ 8 * B * ((diskArea 200).toReal * (20 * X)))
    · gcongr
    exact le_of_eq (by ring)
  refine ⟨ENNReal.ofReal_le_ofReal (bound.trans
    ((mul_le_mul_of_nonneg_right small px.le).trans_eq (by ring))), ?_⟩
  rw [← ENNReal.ofReal_add (by unfold cost; positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h8 := (power_mono ox (by decide : 8 ≤ 36)).trans sx
  apply le_trans (b := 80 * B * (diskArea 200).toReal * X * X + V * (20 * X) ^ 2)
  · exact add_le_add (bound.trans (by gcongr)) (by gcongr)
  exact le_of_eq (by unfold straightFactor; ring)

end SquarePacking.SquareCovering.Sharp
