module

public import SquarePacking.WastedSpace.SharpWaste.LabelBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One exceptional width before and after transport

The same Jacobian budget controls the images of arbitrary measurable
sets and the distortion of every interval.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {v : Point → ℝ} {s r : ℝ} {ι : Type} {tile : ι → UnitSquare}
  {d : TransportDirection} {δ : ℝ} {F : TransverseFlow v s} {D : ℝ → ℝ}

theorem tail_volume {α : Type*} [MeasureSpace α] {f : α → ℝ}
    (ii : Integrable f) (nn : ∀ x, 0 ≤ f x) {τ : ℝ} (ht : 0 < τ) :
    volume {y | τ ≤ f y} ≤ ENNReal.ofReal ((∫ y, f y) / τ) := by
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ nn) ii τ
  have b := (le_div_iff₀ ht).mpr ((mul_comm _ _).trans_le h)
  simpa only [measureReal_def, ENNReal.ofReal_toReal (ii.measure_ge_lt_top ht).ne] using
    ENNReal.ofReal_le_ofReal b

theorem EntryBudget.image (budget : EntryBudget tile δ d F r D)
    (hv : ContDiff ℝ 1 v) {G : Set ℝ} (mg : MeasurableSet G) {t : ℝ} (ht : t ∈ Icc s r) :
    volume (F.position t '' G) ≤ volume G + ENNReal.ofReal (∫ y, D y) := by
  refine (section_image_le_measure_add_jacobian_error mg
    (fun y _ => (F.hasDerivAt_position hv t y).hasDerivWithinAt)).trans
    (add_le_add le_rfl ?_)
  rw [ofReal_integral_eq_lintegral_ofReal budget.integrable (ae_of_all _ budget.nonneg)]
  exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (budget.jac y t ht)

theorem EntryBudget.width (budget : EntryBudget tile δ d F r D)
    (hv : ContDiff ℝ 1 v) {a b t : ℝ} (ab : a ≤ b) (ht : t ∈ Icc s r) :
    |F.position t b - F.position t a - (b - a)| ≤ ∫ y in Icc a b, D y := by
  have der (y) : HasDerivAt (fun u => F.position t u - u) (F.jacobian t y - 1) y :=
    (F.hasDerivAt_position hv t y).sub (hasDerivAt_id' _)
  have c : Continuous (fun y => F.jacobian t y - 1) :=
    ((F.continuous_jacobian hv).comp (continuous_const.prodMk continuous_id')).sub continuous_const
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => der u)
    (c.intervalIntegrable (μ := volume) a b)
  rw [show F.position t b - F.position t a - (b - a) =
    F.position t b - b - (F.position t a - a) by ring, ← eq,
    intervalIntegral.integral_of_le ab, ← integral_Icc_eq_integral_Ioc]
  exact abs_integral_le_integral_abs.trans (integral_mono c.abs.integrableOn_Icc
    budget.integrable.integrableOn fun y => budget.jac y t ht)

theorem EntryBudget.covers (budget : EntryBudget tile δ d F r D) (hv : ContDiff ℝ 1 v)
    {x a t S R : ℝ} (ht : t ∈ Icc s r) (ns : 0 < S)
    (move : |F.position t x - a| + R + (∫ y in Icc (x - S) (x + S), D y) ≤ S) :
    Icc (a - R) (a + R) ⊆ F.position t '' Icc (x - S) (x + S) := by
  rw [section_image F]
  have left := (budget.width hv (by linarith : x - S ≤ x) ht).trans
    (setIntegral_mono_set budget.integrable.integrableOn (ae_of_all _ budget.nonneg)
      (Filter.Eventually.of_forall (Icc_subset_Icc le_rfl (by linarith : x ≤ x + S))))
  have right := (budget.width hv (by linarith : x ≤ x + S) ht).trans
    (setIntegral_mono_set budget.integrable.integrableOn (ae_of_all _ budget.nonneg)
      (Filter.Eventually.of_forall (Icc_subset_Icc (by linarith : x - S ≤ x) le_rfl)))
  exact Icc_subset_Icc (by linarith [(abs_le.mp left).1, le_abs_self (F.position t x - a)])
    (by linarith [(abs_le.mp right).1, neg_le_abs (F.position t x - a)])

end SquarePacking.WastedSpace.SharpWaste
