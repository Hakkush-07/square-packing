module

public import SquarePacking.WastedSpace.SharpWaste.TubeJacobian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Propagation on a moving window without a lifetime factor

The phase residual is measured along the paths starting on the anchor
section. The two spatial variation costs are integrated over the swept
window. All three costs may vanish.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {v : Point → ℝ} {t₀ : ℝ}

/-- Window estimate with the phase residual left explicit. It applies at a time
on either side of the anchor. The two section endpoints need not be stationary. -/
theorem window_transport (F : TransverseFlow v t₀) (hv : ContDiff ℝ 1 v)
    {f : Point → ℝ} (hf : ContDiff ℝ 1 f)
    {x z l r t : ℝ} (hx : x ≤ z) (anchor : t₀ ∈ Icc l r) (ht : t ∈ Icc l r)
    {H K : ℝ → ℂ} (mh : Measurable H) (nh : ∀ y, ‖H y‖ = 1)
    (mk : Measurable K) (nk : ∀ y, ‖K y‖ = 1) {c : ℂ} (hc : ‖c‖ = 1) (s : ℝ) :
    let q := sourceIntegral F t f
    let c' := drifted c s (F.position t x - x) (q x)
    let W := windowCost F x z l r
    (∫ u in Icc (F.position t x) (F.position t z), sectionError K c' s u) ≤
      (∫ y in Icc x z, sectionError H c s y) +
      (∫ y in Icc x z, pathResidual H K (F.position t) q y) +
      2 * W v + (z - x) * (2 * Real.pi * (W f + |s| * W v)) := by
  intro q c' W
  obtain ⟨J, ij, _, mass, bound⟩ := window_distortion F hv x z anchor
  have cq : Continuous q := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y u => f (F.position u y, u))
    exact hf.continuous.comp ((F.continuous_position.comp continuous_swap).prodMk continuous_snd)
  have cf : Continuous (F.position t) :=
    F.continuous_position.comp (continuous_const.prodMk continuous_id')
  have ic : IntegrableOn (pathResidual H K (F.position t) q) (Icc x z) := by
    apply (integrableOn_const (C := (2 : ℝ)) measure_Icc_lt_top.ne).mono'
      ((((mk.comp cf.measurable).mul (continuous_gridPhase.comp cq).measurable).sub
        mh).norm.aestronglyMeasurable)
    refine ae_of_all _ fun y => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le ..).trans_eq (by norm_num [nk, nh, norm_mul])
  have fin : volume (F.position t '' Icc x z) ≠ ⊤ := by
    rw [section_image]
    exact measure_Icc_lt_top.ne
  have step := transported_fit F hv t measurableSet_Icc measure_Icc_lt_top.ne fin
    mh nh mk nk hc s (F.position t x - x) (q x) q (ic.add (ij.const_mul 2))
    (fun y _ => add_le_add le_rfl (mul_le_mul_of_nonneg_left (bound t ht y) (by norm_num)))
    (D := W f + |s| * W v) (fun y hy =>
      (relative_drift F hv hf s t hy).trans (add_le_add (tube_le_window F hf hx anchor ht)
        (mul_le_mul_of_nonneg_left (tube_le_window F hv hx anchor ht) (abs_nonneg s))))
  rw [section_image, integral_add' ic (ij.const_mul 2), integral_const_mul,
    mass, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hx), ← add_assoc] at step
  exact step

/-- A common estimate for restarted and long windows. No division by a
small local budget occurs. Take s = 0 on a long window. -/
theorem window_budget {C β E l s v q R A Z : ℝ} (hl : 0 ≤ l)
    (vel : v ≤ C * E) (src : q ≤ C * β * E)
    (res : R ≤ C * E)
    (step : Z ≤ A + R + 2 * v + l * (2 * Real.pi * (q + |s| * v))) :
    Z ≤ A + C * E * (3 + 2 * Real.pi * l * (β + |s|)) := by
  apply step.trans
  calc
    _ ≤ A + C * E + 2 * (C * E) + l * (2 * Real.pi * (C * β * E + |s| * (C * E))) := by
      gcongr
    _ = _ := by ring

/-- Uniform as the budget tends to zero. At zero the right side is zero. -/
theorem long_window_budget {C B T l v q R Z : ℝ} (hc : 0 ≤ C) (hb : 0 ≤ B)
    (ht : 0 < T) (hl : T / 2 ≤ l)
    (vel : v ≤ C * B) (src : q ≤ C * B * B) (res : R ≤ C * B)
    (step : Z ≤ R + 2 * v + l * (2 * Real.pi * q)) :
    Z / l ≤ C * B * (6 / T + 2 * Real.pi * B) := by
  have pos : 0 < l := by linarith
  have b := window_budget (A := 0) (s := 0) pos.le vel src res
    (Z := Z) (by simpa using step)
  rw [abs_zero, add_zero, zero_add] at b
  apply (div_le_iff₀ pos).mpr
  apply b.trans
  have t : 3 * T ≤ 6 * l := by linarith
  rw [mul_assoc (C * B)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc hb)
  rw [add_mul, div_mul_eq_mul_div]
  linarith only [(le_div_iff₀ ht).mpr t]

end SquarePacking.WastedSpace.SharpWaste
