module

public import SquarePacking.Deficiency.Rectangle.Fields
import Mathlib.Tactic.Ring

/-! # A common column bound for the smoothed inclination and speed -/

public section

open Set MeasureTheory
open scoped ENNReal Interval
open SquarePacking.WastedSpace.SharpWaste SquarePacking.WastedSpace.SharpWaste.Spans

namespace SquarePacking.Deficiency.Rectangle

/-- A measurable majorant for the supremum in each column. The same
function pays for every trajectory, regardless of its length. -/
theorem field_projection :
    ∃ C > (0 : ℝ), ∀ {m : ℕ} {a b δ : ℝ} (P : Packing (Fin m) a b), 0 ≤ a → 0 ≤ b →
      0 < δ → δ ≤ Real.pi / 8 → ∃ M : ℝ → ℝ≥0∞, Measurable M ∧
        (∫⁻ x, M x) ≤ ENNReal.ofReal (C * P.waste) ∧ ∀ x y,
          ENNReal.ofReal (‖capField P.pinwheelCompletion δ (x, y)‖ +
            |capVelocity P.pinwheelCompletion δ (x, y)|) ≤ M x := by
  obtain ⟨C, pc, grad⟩ := field_gradients
  let A := (diskArea 10).toReal
  have na : 0 ≤ A := ENNReal.toReal_nonneg
  refine ⟨3 * C * (1 + A), by positivity, ?_⟩
  intro m a b δ P ha hb hp hs
  let tile := P.pinwheelCompletion
  have hd := P.pinwheelCompletion_disjoint ha hb
  let w := fun p => C * wasteAt tile p
  let W := fun p => ENNReal.ofReal (w p)
  have mw : Measurable w := measurable_const.mul (measurable_wasteAt _)
  have mW : Measurable W := mw.ennreal_ofReal
  let B := fun p => W p + W p + W p
  have mb : Measurable B := (mW.add mW).add mW
  refine ⟨fun x => ∫⁻ y, B (x, y), mb.lintegral_prod_right, ?_, ?_⟩
  · have hv := P.volume_pinwheelCompletion_uncovered ha
    have nw := P.waste_nonneg ha hb
    obtain ⟨iw, wt⟩ := integral_wasteAt tile (hv.trans_ne ENNReal.ofReal_ne_top)
    have total : (∫⁻ p, W p) = ENNReal.ofReal (C * (A * P.waste)) := by
      unfold W w
      rw [← ofReal_integral_eq_lintegral_ofReal (iw.const_mul C)
        (ae_of_all _ fun _ => mul_nonneg pc.le ENNReal.toReal_nonneg),
        integral_const_mul, wt, hv, ENNReal.toReal_ofReal nw]
    rw [← lintegral_prod B mb.aemeasurable, ← Measure.volume_eq_prod]
    unfold B
    rw [lintegral_add_right _ mW, lintegral_add_left mW, total,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    linarith only [show 0 ≤ C * P.waste by positivity]
  intro x y
  have gg := cap_lines hd hp hs mw (fun p => (grad _ hd hp hs p).1)
    (fun p => (grad _ hd hp hs p).2.1) .horizontal (-5) y x
  have ff := component_controlled .horizontal (b := w)
    ((field_regular hd hp hs).2.1.of_le (by simp))
    (fun p => (grad _ hd hp hs p).2.2) (-5) y x
  change ENNReal.ofReal |‖capField tile δ (x, y)‖ - ‖capField tile δ (x, -5)‖| ≤
    ∫⁻ z in uIcc (-5) y, W (x, z) + W (x, z) at gg
  change ENNReal.ofReal |capVelocity tile δ (x, y) - capVelocity tile δ (x, -5)| ≤
    ∫⁻ z in uIcc (-5) y, W (x, z) at ff
  obtain ⟨zg, zf⟩ := outside_fields P ha hb hp hs (.inl (by norm_num : (-5 : ℝ) ≤ -1)) x
  unfold tile at gg ff
  rw [zg, norm_zero, sub_zero, abs_of_nonneg (norm_nonneg _)] at gg
  rw [zf, sub_zero] at ff
  apply (ENNReal.ofReal_add_le ..).trans ((add_le_add gg ff).trans ?_)
  have mx : Measurable (fun z => W (x, z)) := mW.comp (measurable_const.prodMk measurable_id')
  rw [← lintegral_add_right _ mx]
  exact setLIntegral_le_lintegral _ _

end SquarePacking.Deficiency.Rectangle
