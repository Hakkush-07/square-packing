module

public import SquarePacking.Deficiency.Rectangle.FieldProjection
public import SquarePacking.Deficiency.StripFlow.Strips
public import SquarePacking.WastedSpace.SharpWaste.Spans.UniformTravel
import SquarePacking.WastedSpace.UniformWaste
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The reference path on a wide strip

Work on the padded square. Its side n enters only as the end of the
trajectory. Projection and the small angle on the reference label keep
the source below a quarter turn, independently of that end. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.Rectangle

open WastedSpace.SharpWaste StripFlow ColumnPitch StripCover

variable {m n : ℕ} {Q : Packing (Fin m) n n} {T : Transport Q} {y H e : ℝ}

/-- A single bound for displacement and for the first moment on any
continuous path, with no restriction on the duration. -/
theorem path_bounds :
    ∃ J > (0 : ℝ), ∀ {m n : ℕ} (Q : Packing (Fin m) n n),
      (∀ (T : Transport Q) t y, |T.path y t - y| ≤ J * Q.waste) ∧
      ∀ f : ℝ → ℝ, Continuous f → ∀ a b : ℝ,
        (∫ x in Icc a b, |signedField Q.pinwheelCompletion cap (x, f x)|) ≤ J * Q.waste := by
  obtain ⟨A, pa, travel⟩ := Spans.uniform_travel
  obtain ⟨B, pb, column⟩ := field_projection
  refine ⟨A + B, by positivity, ?_⟩
  intro m n Q
  have hn := Nat.cast_nonneg (α := ℝ) n
  have nw := Q.waste_nonneg hn hn
  constructor
  · intro T t y
    exact (travel Q hn cap_pos cap_range (d := .horizontal) T.F t y).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right pb.le) nw)
  intro f cf a b
  obtain ⟨M, _, cost, point⟩ := column Q hn hn cap_pos cap_range
  have c := (contDiff_signedField _ (Q.pinwheelCompletion_disjoint hn hn) cap_pos).continuous
  have ci : Continuous (fun x => |signedField Q.pinwheelCompletion cap (x, f x)|) :=
    (c.comp (continuous_id'.prodMk cf)).abs
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left pa.le) nw)
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg pb.le nw),
    ofReal_integral_eq_lintegral_ofReal ci.integrableOn_Icc (ae_of_all _ fun _ => abs_nonneg _)]
  apply le_trans _ ((setLIntegral_le_lintegral (Icc a b) M).trans cost)
  exact lintegral_mono fun x => (ENNReal.ofReal_le_ofReal
    ((Complex.abs_re_le_norm (capField Q.pinwheelCompletion cap (x, f x))).trans
      (le_add_of_nonneg_right (abs_nonneg _)))).trans (point x (f x))

/-- The horizontal exit phase determines the small representative of
the source once the product of tilt and projected cost is small. -/
theorem anchor_source (g : T.Good y H e) {D : ℝ}
    (cost : (∫ x in times n, |T.angle y x|) ≤ D) (small : 16 * e * D ≤ 1) :
    ∀ t ∈ times n, |T.source y t| ≤ e := by
  have hi := right_mem_Icc.mpr (duration n)
  have whole : |T.source y (n + 5)| ≤ 1 / 4 := by
    rw [T.source_eq y hi, abs_of_nonneg (integral_nonneg (T.rate_nn y))]
    have cmp (x) (hx : x ∈ times n) : T.rate y x ≤ 4 * e * |T.angle y x| := by
      have h := T.angle_le g.low g.center hx
      have z := secant_difference h (show |(0 : ℝ)| ≤ e by simpa using g.nonneg)
        ((g.low.trans (half_le_self cap_pos.le)).trans cap_small)
      rw [Real.cos_zero, inv_one, sub_zero] at z
      exact (le_abs_self _).trans z
    have h := setIntegral_mono_on (μ := volume) (T.continuous_rate y).integrableOn_Icc
      ((T.continuous_angle y).abs.integrableOn_Icc.const_mul (4 * e)) measurableSet_Icc cmp
    rw [integral_const_mul] at h
    apply h.trans
    exact (mul_le_mul_of_nonneg_left cost (mul_nonneg (by norm_num) g.nonneg)).trans
      (by linarith only [small])
  let q := T.source y (n + 5)
  have r : round q = 0 := round_eq_zero_iff.mpr
    ⟨by linarith [(abs_le.mp whole).1], by linarith [(abs_le.mp whole).2]⟩
  have final := (boundaryPhaseDefect_bounds q).1.trans g.exit_phase
  rw [integerDistance, r, Int.cast_zero, sub_zero] at final
  have bound : T.source y (n + 5) ≤ e := (le_abs_self q).trans (by
    change |q| ≤ e
    linarith only [abs_nonneg q, final])
  rw [T.source_eq y hi] at bound
  intro t ht
  rw [T.source_eq y ht, abs_of_nonneg (integral_nonneg (T.rate_nn y))]
  exact (setIntegral_mono_set (T.continuous_rate y).integrableOn_Icc
    (ae_of_all _ (T.rate_nn y)) (Filter.Eventually.of_forall (Icc_subset_Icc le_rfl ht.2))).trans
      bound

theorem path_energy (T : Transport Q) (y : ℝ) :
    (∫ t in times n, |T.angle y t| ^ 2) ≤ 2 * |T.source y (n + 5)| := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two)
  rw [T.source_eq y (right_mem_Icc.mpr (duration n)), ← integral_const_mul]
  exact integral_mono ((T.continuous_angle y).abs.pow 2).integrableOn_Icc
    ((T.continuous_rate y).integrableOn_Icc.const_mul 2) (T.rate_bound y)

end SquarePacking.Deficiency.Rectangle
