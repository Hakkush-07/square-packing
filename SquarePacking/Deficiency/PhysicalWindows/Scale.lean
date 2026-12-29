module

public import SquarePacking.Deficiency.PhysicalWindows.Projection
public import SquarePacking.Deficiency.PhysicalWindows.Launch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The physical short windows at the rescaled weight -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.PhysicalWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope

/-- Leave twelve units of slack at the right edge. Both the shape
constant and the tolerance on the inverse width are independent of
the packing, the height and the anchor. -/
theorem physical_steps {w : ℝ → ℝ} {s : ℝ} (hw : ContDiff ℝ 2 w)
    (range : ∀ z, w z ∈ Icc 0 1) (supp : ∀ z ∉ Icc s (1 - s), w z = 0)
    (mass : 0 < ∫ z, w z) :
    let m := ∫ z, w z
    ∃ B V : ℝ, 0 < B ∧ 0 < V ∧ ∀ {ι : Type} (tile : ι → UnitSquare)
      {δ U H b ξ N C e : ℝ}, 24 ≤ U → 22 ≤ s * U → 5 ≤ H →
      0 ≤ b → b ≤ e * δ → δ ≤ e → B / U ≤ e → C * (N * b) ≤ 12 →
      ∀ (d : TransportDirection) (z : Point)
        (F : TransverseFlow (d.sectionVelocity (capVelocity tile δ)) z.2),
      let Q := step tile δ d z F (fun x => w (x / U)) U H (U - 12) m (B / U) ξ b
      Shape Q U H b (m * ξ) V N C e ∧ Smooth Q U V := by
  intro m
  obtain ⟨B, pb, scale⟩ := rescale_lipschitz hw range supp mass
  let V := 1 + B + 1 / m
  have pm : 0 < m := mass
  have pv : 0 < V := by unfold V; positivity
  refine ⟨B, V, pb, pv, ?_⟩
  intro ι tile δ U H b ξ N C e wide left duration nb rel cap change cost d z F Q
  have pu : 0 < U := by linarith
  have bv : B ≤ V := by unfold V; linarith [show 0 < 1 / m by positivity]
  have one : 1 ≤ V := by unfold V; linarith [show 0 < 1 / m by positivity]
  have width : U ≤ V * (U * m) := by
    have h : 1 / m ≤ V := by unfold V; linarith
    rw [mul_left_comm]
    exact le_mul_of_one_le_right pu.le ((div_le_iff₀ pm).mp h)
  obtain ⟨W, lip, lip'⟩ := scale (D := U - 12) pu (by linarith)
    (by linarith only [left])
  have dec : U - 12 ≤ U := by linarith
  have small : (U - 12) * (B / U ^ 2) ≤ e := by
    apply (mul_le_mul_of_nonneg_right dec (by positivity : 0 ≤ B / U ^ 2)).trans
    exact (show U * (B / U ^ 2) = B / U by field_simp).le.trans change
  have bound : (U - 12) * (B / U) ≤ V := by
    apply (mul_le_mul_of_nonneg_right dec (by positivity : 0 ≤ B / U)).trans
    rwa [mul_div_cancel₀ _ pu.ne']
  refine ⟨⟨step_spec .., duration, pu, nb, rel, cap, le_rfl, ?_, ?_, ⟨_, W, small⟩,
    change, dec.trans width, bound⟩, ⟨width, ?_, ?_⟩⟩
  · change 12 ≤ U - 12
    linarith
  · change U - 12 + _ ≤ U
    linarith
  · refine ⟨W.cont, W.support, fun x => ?_, fun x y => ?_⟩
    · exact (abs_of_nonneg (W.range x).1).le.trans ((W.range x).2.trans one)
    exact (lip x y).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right bv pu.le) (abs_nonneg _))
  refine ⟨(W.regular.continuous_deriv le_rfl).neg, ?_, ?_, ?_⟩
  · intro x out
    exact neg_eq_zero.mpr (W.zero_deriv _ fun h => out
      ⟨by linarith [h.1], (show x ≤ U - 12 by linarith [h.2])⟩)
  · intro x
    rw [abs_neg]
    exact (W.bound_deriv _).trans (div_le_div_of_nonneg_right bv pu.le)
  intro x y
  rw [neg_sub_neg, abs_sub_comm, div_div]
  apply (lip' x y).trans
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [sq]
  exact div_le_div_of_nonneg_right bv (by positivity)

end SquarePacking.Deficiency.PhysicalWindows
