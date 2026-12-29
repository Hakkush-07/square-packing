module

public import SquarePacking.Deficiency.PhysicalWindows.Penalty
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two test functions on a moving interval -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.PhysicalWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ} {Q : Tube tile δ}

/-- Test size and variation at scale U. We will use this with w and
with −w′. The size for the second test is smaller by a factor U. -/
structure Test (g : ℝ → ℝ) (D U V : ℝ) : Prop where
  cont : Continuous g
  support : ∀ z ∉ Icc 0 D, g z = 0
  size : ∀ x, |g x| ≤ V
  lip : ∀ x y, |g x - g y| ≤ V / U * |x - y|

def signal (Q : Tube tile δ) (t z : ℝ) :=
  phaseSection tile Q.d t (Q.F.position t Q.a + z)

theorem trace_signal (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (Q : Tube tile δ) (t : ℝ) : Trace (signal Q t) :=
  ⟨(measurable_phaseSection hd Q.d t).comp (measurable_const.add measurable_id),
    fun _ => (norm_phaseSection ..).le⟩

variable {g : ℝ → ℝ} {U V : ℝ}

def sample (Q : Tube tile δ) (g : ℝ → ℝ) (t y : ℝ) : ℂ :=
  (g (Q.F.position t y - Q.F.position t Q.a) : ℂ) * phaseSection tile Q.d t (Q.F.position t y)

theorem Test.pull (W : Test g Q.D U V)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (cv : ContDiff ℝ 1 (Q.d.sectionVelocity (capVelocity tile δ)))
    {t : ℝ} (fit : Q.D ≤ Q.width t) :
    IntegrableOn (fun y => (Q.F.jacobian t y : ℂ) * sample Q g t y) (Icc Q.a Q.b) ∧
    moment g (signal Q t) = ∫ y in Icc Q.a Q.b, (Q.F.jacobian t y : ℂ) * sample Q g t y := by
  let a := Q.F.position t Q.a
  let b := Q.F.position t Q.b
  let f := fun x => (g (x - a) : ℂ) * phaseSection tile Q.d t x
  have eq : moment g (signal Q t) = ∫ x in Q.F.position t '' Icc Q.a Q.b, f x := by
    rw [section_image, setIntegral_eq_integral_of_forall_compl_eq_zero (f := f)
      (fun x hx => by
        have out : x - a ∉ Icc 0 Q.D := by
          change x ∉ Icc a b at hx
          change Q.D ≤ b - a at fit
          exact fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩
        simp [f, W.support _ out]), ← integral_add_left_eq_self f a]
    simp only [moment, f, add_sub_cancel_left, signal, a]
  have hf : IntegrableOn f (Q.F.position t '' Icc Q.a Q.b) := by
    rw [section_image]
    apply (integrableOn_const (C := V) measure_Icc_lt_top.ne).mono'
      ((Complex.measurable_ofReal.comp (W.cont.measurable.comp (measurable_id.sub
        measurable_const))).mul (measurable_phaseSection hd Q.d t)).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      change ‖f x‖ ≤ V
      simpa only [f, norm_mul, norm_phaseSection, mul_one, Complex.norm_real, Real.norm_eq_abs]
        using W.size (x - a)
  have der (y) (_ : y ∈ Icc Q.a Q.b) :=
    (Q.F.hasDerivAt_position cv t y).hasDerivWithinAt (s := Icc Q.a Q.b)
  have inj := (Q.F.bijective t).injective.injOn (s := Icc Q.a Q.b)
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc der inj f).mp hf
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Icc der inj f] at eq
  simpa only [abs_of_pos (Q.F.jacobian_pos _ _), Complex.real_smul, sample, f, a]
    using And.intro h eq

theorem test_error {w v j : ℝ} {H K : ℂ} {p q : ℝ}
    (unitH : ‖H‖ = 1) (unitK : ‖K‖ = 1) (size : |w| ≤ V) :
    ‖(j : ℂ) * (w * K) * gridPhase p - (v : ℂ) * H‖ ≤
      V * (|j - 1| + (‖K * gridPhase q - H‖ + 8 * |q - p|)) + |w - v| := by
  have pv := (abs_nonneg _).trans size
  have shift : ‖K * gridPhase p - H‖ ≤ ‖K * gridPhase q - H‖ + 8 * |q - p| := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (K * gridPhase q) _).trans
    rw [add_comm, ← mul_sub, norm_mul, unitK, one_mul, abs_sub_comm]
    exact add_le_add le_rfl ((norm_gridPhase_sub_le ..).trans
      (mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (abs_nonneg _)))
  rw [show (j : ℂ) * (w * K) * gridPhase p - (v : ℂ) * H =
    (w : ℂ) * (((j - 1 : ℝ) : ℂ) * (K * gridPhase p) + (K * gridPhase p - H)) +
      ((w - v : ℝ) : ℂ) * H by push_cast; ring]
  apply (norm_add_le ..).trans
  rw [norm_mul, norm_mul, unitH, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  refine add_le_add (mul_le_mul size ((norm_add_le ..).trans (add_le_add ?_ shift))
    (norm_nonneg _) pv) le_rfl
  rw [norm_mul, norm_mul, norm_gridPhase, unitK, mul_one, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

end SquarePacking.Deficiency.PhysicalWindows
