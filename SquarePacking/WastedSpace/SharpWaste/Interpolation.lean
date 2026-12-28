module

public import SquarePacking.WastedSpace.SharpWaste.TranslatedStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Area cost of interpolating the comparison field

The two barrier operations and the cap have Lipschitz constant
one. Charge a slab of height at most one using its own physical
budget. The positions of the slabs play no role in this estimate.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {v f g : Point → ℝ} {s l r a b d M : ℝ} {w : ℝ → ℝ}

theorem continuous_wallMean (F : TransverseFlow v s) (a : ℝ) (hw : SectionWeight w d M)
    (hf : Continuous f) : Continuous (wallMean F a w d M f) := by
  unfold wallMean weightedMean
  apply Continuous.div_const
  exact continuous_parametric_integral_of_continuous
    (f := fun t x => w x * f (F.position t a + x, t))
    ((hw.cont.comp continuous_snd).mul (hf.comp
      ((((F.continuous_trajectory a).comp continuous_fst).add continuous_snd).prodMk
        continuous_fst))) isCompact_Icc

def interpolate (P : ℝ → ℝ) (l r t : ℝ) :=
  (1 - (t - l) / (r - l)) * P l + (t - l) / (r - l) * P r

theorem interpolate_error {P : ℝ → ℝ} {t ε : ℝ} (lr : l < r) (ht : t ∈ Icc l r)
    (hl : |P l - P t| ≤ ε) (hr : |P r - P t| ≤ ε) :
    |interpolate P l r t - P t| ≤ ε := by
  let q := (t - l) / (r - l)
  have low : 0 ≤ q := div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr lr.le)
  have high : q ≤ 1 :=
    (div_le_one (sub_pos.mpr lr)).mpr (by linarith [ht.2])
  rw [show interpolate P l r t - P t = (1 - q) * (P l - P t) + q * (P r - P t) by
    unfold interpolate q; ring]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul, abs_of_nonneg low, abs_of_nonneg (sub_nonneg.mpr high)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr high))
    (mul_le_mul_of_nonneg_left hr low)).trans_eq (by ring)

theorem interpolation_cost (F : TransverseFlow v s) (hv : Continuous v)
    (speed : ∀ p, ‖v p‖ ≤ 1) (hf : ContDiff ℝ 1 f)
    (hg : Continuous g) (grad : ∀ p, ‖fderiv ℝ f p‖ ≤ g p)
    (hw : SectionWeight w d M) (ab : a ≤ b)
    (room : ∀ y ∈ Icc l r, F.position y a + d ≤ F.position y b)
    (lr : l < r) (short : r - l ≤ 1) {J : ℝ} (nj : 0 ≤ J)
    (ratio : ∀ y ∈ Icc l r, F.position y b - F.position y a ≤ J * M)
    (K σ τ : ℝ) :
    let P := fun t => |wallMean F a w d M f t - σ|
    let V := comparison K σ τ
    (∫ t in Icc l r, (F.position t b - F.position t a) *
      |V (interpolate P l r t) - V (P t)|) ≤ J * Restart.swept F g a b l r := by
  intro P V
  have cp : Continuous P :=
    ((continuous_wallMean F a hw hf.continuous).sub continuous_const).abs
  have cv : Continuous V := by unfold V comparison; fun_prop
  have ci : Continuous (interpolate P l r) := by unfold interpolate; fun_prop
  have c := ((F.continuous_trajectory b).sub (F.continuous_trajectory a)).mul
    (((cv.comp ci).sub (cv.comp cp)).abs)
  let B := Restart.swept F g a b l r
  have nb : 0 ≤ B := swept_nonneg F (fun p => (norm_nonneg _).trans (grad p)) a b lr.le
  have np := hw.pos
  refine (setIntegral_mono_on c.integrableOn_Icc
    (integrableOn_const (C := J * B) measure_Icc_lt_top.ne) measurableSet_Icc ?_).trans ?_
  · intro t ht
    have bound (u) (hu : u ∈ Icc l r) : |P u - P t| ≤ B / M := by
      apply (abs_abs_sub_abs_le_abs_sub ..).trans
      rw [sub_sub_sub_cancel_right]
      exact wall_mean_change F hv speed hf hg grad hw ab room hu ht
    have err := (comparison_lipschitz K σ τ _ _).trans
      (interpolate_error lr ht (bound l ⟨le_rfl, lr.le⟩) (bound r ⟨lr.le, le_rfl⟩))
    exact (mul_le_mul (ratio t ht) err (abs_nonneg _) (by positivity)).trans_eq (by
      field_simp)
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]
  exact mul_le_of_le_one_left (by positivity) (max_le short (by norm_num))

end SquarePacking.WastedSpace.SharpWaste
