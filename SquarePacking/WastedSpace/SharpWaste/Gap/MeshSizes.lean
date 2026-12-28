module

public import SquarePacking.WastedSpace.SharpWaste.Gap.RunLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Prescribing the translation step before the time error
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real

variable {a S B ε m : ℝ}

/-- The clock accuracy and time error can shrink independently of
the relative width discarded for short spans. The latter is O(1/m). -/
theorem mesh_sizes (pa : 0 < a) (ps : 0 < S) (pB : 0 < B) (pe : 0 < ε) (pm : 0 < m) :
    let η := 10 * (S + 1) / m
    ∃ q τ e : ℝ, 0 < q ∧ q ≤ ε ∧ 4 * q ≤ √(2 * a) / 2 ∧
      ((4 * S + η) * 3 + 1) * q ≤ η * √(2 * a) ∧
      0 < τ ∧ τ < 2 * B ∧ τ ≤ ε / (m * a) ∧ 4 * a * τ < 8 / m ∧
      0 < e ∧ e ≤ q ∧ e ≤ 1 ∧ e ≤ η ∧ e * (τ + 9) ≤ η * τ / 2 ∧
      8 / m / 9 + m * e ≤ 1 / m ∧ m * e ≤ (2 * (S + 1) / m) / 4 := by
  intro η
  have pη : 0 < η := by unfold η; positivity
  let q := min ε (min (√(2 * a) / 8) (η * √(2 * a) / ((4 * S + η) * 3 + 1)))
  have pq : 0 < q := by unfold q; positivity
  let τ := min B (min ε 1 / (m * a))
  have pt : 0 < τ := by unfold τ; positivity
  let e := min (min q 1) (min η (min (η * τ / 2 / (τ + 9)) (1 / (9 * m ^ 2))))
  have le : (e ≤ q ∧ e ≤ 1) ∧ e ≤ η ∧ e ≤ η * τ / 2 / (τ + 9) ∧ e ≤ 1 / (9 * m ^ 2) := by
    simp only [← le_min_iff]
    exact le_rfl
  have t : τ ≤ min ε 1 / (m * a) := min_le_right ..
  have b : m * e ≤ 1 / (9 * m) := by
    apply (mul_le_mul_of_nonneg_left le.2.2.2 pm.le).trans_eq
    field_simp
  refine ⟨q,τ,e,pq,min_le_left ..,?_,?_,pt,?_,?_,?_,by unfold e; positivity,le.1.1,
    le.1.2,le.2.1,(le_div_iff₀ (by positivity)).mp le.2.2.1,?_,?_⟩
  · have w : q ≤ √(2 * a) / 8 := (min_le_right ..).trans (min_le_left ..)
    linarith
  · exact (le_div_iff₀' (by positivity)).mp ((min_le_right ..).trans (min_le_right ..))
  · exact lt_of_le_of_lt (min_le_left ..) (by linarith)
  · exact t.trans (div_le_div_of_nonneg_right (min_le_left ..) (by positivity))
  · have w := ((le_div_iff₀ (by positivity)).mp t).trans (min_le_right ..)
    exact (lt_div_iff₀ pm).mpr (by linarith only [w])
  · apply (add_le_add le_rfl b).trans_eq
    field_simp
    ring
  apply b.trans
  field_simp
  linarith

theorem nine_bins (ps : 0 < S) (pm : 0 < m) :
    (9 : ℝ) - m * (8 / m) ≤ m * (2 * (S + 1) / m) / (2 * (S + 1)) := by
  field_simp
  linarith

end SquarePacking.WastedSpace.SharpWaste.Gap
