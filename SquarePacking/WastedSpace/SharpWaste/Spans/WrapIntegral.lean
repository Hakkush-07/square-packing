module

public import SquarePacking.WastedSpace.SharpWaste.Spans.WrapCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrating the wrap inequality along a pair

The positive gain is charged to the rise of secants. The absolute
gain needed only for wraps is charged to the angle difference, with
a coefficient proportional to the target cap.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Real

theorem wrap_integral {I : Set ℝ} (mi : MeasurableSet I) {u v : ℝ → ℝ}
    {right : Bool} {H E C z : ℝ}
    (iu : IntegrableOn (fun t => (cos (u t))⁻¹ - 1) I)
    (iv : IntegrableOn (fun t => (cos (v t))⁻¹ - 1) I)
    (nh : 0 ≤ H) (sh : H ≤ 1 / 2)
    (angles : ∀ t ∈ I, u t ∈ Icc 0 H ∧ v t ∈ Icc 0 H)
    (phase : 4 * integerDistance (directed right (∫ t in I, (cos (v t))⁻¹ - 1) -
      directed right (∫ t in I, (cos (u t))⁻¹ - 1) - directed right z) ≤ E)
    (nz : 0 ≤ z) (cap : z ≤ C) (sc : C ≤ 1 / 4) (ne : 0 ≤ E) (se : E ≤ 1 / 2) :
    ENNReal.ofReal z ≤ (∫⁻ t in I, ENNReal.ofReal (rise (u t) (v t))) +
      ENNReal.ofReal (E / 4) + ENNReal.ofReal (4 * C * H) *
        ∫⁻ t in I, ENNReal.ofReal |v t - u t| := by
  have nc := nz.trans cap
  let Δ := fun t => (cos (v t))⁻¹ - (cos (u t))⁻¹
  have id : IntegrableOn Δ I := by
    simpa only [IntegrableOn,Pi.sub_apply,sub_sub_sub_cancel_right,Δ] using
      (show IntegrableOn (fun t => ((cos (v t))⁻¹ - 1) - ((cos (u t))⁻¹ - 1)) I from iv.sub iu)
  have diff : (∫ t in I, (cos (v t))⁻¹ - 1) - (∫ t in I, (cos (u t))⁻¹ - 1) =
      ∫ t in I, Δ t := by
    rw [← integral_sub iv iu]
    simp only [sub_sub_sub_cancel_right,Δ]
  have le : (∫ t in I, (cos (v t))⁻¹ - 1) - (∫ t in I, (cos (u t))⁻¹ - 1) ≤
      ∫ t in I, max (Δ t) 0 := by
    rw [diff]
    exact integral_mono id id.pos_part (fun _ => le_max_left ..)
  have nn : ∀ t, 0 ≤ max (Δ t) 0 := fun _ => le_max_right ..
  have nn' : 0 ≤ ∫ t in I, max (Δ t) 0 := integral_nonneg nn
  have bound := wrap_cost phase nz cap sc ne se nn' le
  rw [diff] at bound
  apply (ENNReal.ofReal_le_ofReal bound).trans
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add nn' (by positivity),
    ofReal_integral_eq_lintegral_ofReal id.pos_part (ae_of_all _ nn),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * C)]
  refine add_le_add le_rfl ?_
  have h := abs_integral_le_integral_abs (f := Δ) (μ := volume.restrict I)
  apply (mul_le_mul_right (ENNReal.ofReal_le_ofReal h) _).trans
  rw [ofReal_integral_eq_lintegral_ofReal id.abs (ae_of_all _ fun _ => abs_nonneg _),
    show 4 * C * H = 2 * C * (2 * H) by ring,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * C),mul_assoc]
  apply mul_le_mul_right
  rw [← lintegral_const_mul' (ENNReal.ofReal (2 * H)) _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' mi
  intro t ht
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (secant_abs (angles t ht).1 (angles t ht).2 sh)

end SquarePacking.WastedSpace.SharpWaste.Spans
