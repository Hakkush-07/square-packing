module

public import SquarePacking.Fourier.DiagonalEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Smoothing a cutoff for two orientations

Smoothing over distance h costs h times the total variation. The first
derivatives retain that variation bound, and each second derivative
gains a factor 1/h by moving one derivative to the kernel.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.TwoOrientationBelow

open Fourier

private theorem translation {u : Point → ℂ} (su : ContDiff ℝ 1 u) (e : Point) :
    (∫⁻ p, ‖u (p + e) - u p‖ₑ) ≤
      ENNReal.ofReal |e.1| * (∫⁻ p, ‖directional (1, 0) u p‖ₑ) +
      ENNReal.ofReal |e.2| * (∫⁻ p, ‖directional (0, 1) u p‖ₑ) := by
  let v := directional (1, 0) u
  let w := directional (0, 1) u
  have hu := su.continuous
  have hv : Continuous v := continuous_directional _ su
  have hw : Continuous w := continuous_directional _ su
  have hx := hasDerivAt_first su.differentiable_one
  have hy := hasDerivAt_second su.differentiable_one
  let xshift (p : Point) : Point := (p.1 + e.1, p.2)
  let X (p : Point) := ‖u (xshift p) - u p‖ₑ
  let Y (p : Point) := ‖u (p + e) - u (xshift p)‖ₑ
  have cx : Continuous xshift := (continuous_fst.add continuous_const).prodMk continuous_snd
  have hX : Measurable X := ((hu.comp cx).sub hu).measurable.eNorm
  have hY : Measurable Y := ((hu.comp (continuous_id.add continuous_const)).sub
    (hu.comp cx)).measurable.eNorm
  have hsplit (p : Point) : ‖u (p + e) - u p‖ₑ ≤ X p + Y p := by
    rw [← ofReal_norm]
    apply (ENNReal.ofReal_le_ofReal (norm_sub_le_norm_sub_add_norm_sub _ (u (xshift p)) _)).trans_eq
    simp only [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, X, Y, add_comm]
  have htrans : (∫⁻ p, X p) ≤ ENNReal.ofReal |e.1| * ∫⁻ p, ‖v p‖ₑ := by
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hX.aemeasurable,
      lintegral_prod_symm _ hv.measurable.eNorm.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun y => lintegral_translation_le (fun x => hx x y)
      (hv.comp (continuous_id.prodMk continuous_const)) e.1
  have hown : (∫⁻ p, Y p) ≤ ENNReal.ofReal |e.2| * ∫⁻ p, ‖w p‖ₑ := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hY.aemeasurable]
    let W (x : ℝ) := ∫⁻ y, ‖w (x, y)‖ₑ
    have hW : Measurable W := hw.measurable.eNorm.lintegral_prod_right'
    calc
      _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal |e.2| * W (x + e.1) := by
        apply lintegral_mono fun x => ?_
        exact lintegral_translation_le (fun y => hy (x + e.1) y)
          (hw.comp (continuous_const.prodMk continuous_id)) e.2
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          (measurePreserving_add_right volume e.1).lintegral_comp hW,
          lintegral_prod _ hw.measurable.eNorm.aemeasurable]
  exact (lintegral_mono hsplit).trans ((lintegral_add_left hX _).trans_le
    (add_le_add htrans hown))

def smooth (u : Point → ℂ) (h : ℝ) : Point → ℂ :=
  spatialConvolution u (fun z => (spatialMollifier h z : ℂ))

private theorem smooth_eq {u : Point → ℂ} (cu : Continuous u) (h : ℝ) (p : Point) :
    smooth u h p = ∫ z, u (p + z) ∂detectorMollifier h := by
  have mf : Measurable (fun z : Point => u (p + z)) := cu.measurable.comp
    (measurable_const.add measurable_id)
  rw [detectorMollifier,integral_map_of_stronglyMeasurable measurable_neg mf.stronglyMeasurable,
    spatialMollifierMeasure,integral_withDensity_eq_integral_toReal_smul
    (contDiff_spatialMollifier h).continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),smooth,spatialConvolution_kernel_variable]
  simp only [ENNReal.toReal_ofReal (spatialMollifier_nonneg h _), Complex.real_smul, sub_eq_add_neg]

theorem smooth_approx {u : Point → ℂ} (su : ContDiff ℝ 1 u) (bd : ∀ p, ‖u p‖ ≤ 1)
    {h A : ℝ} (hh : 0 < h) (ha : 0 ≤ A)
    (hx : (∫⁻ p, ‖directional (1, 0) u p‖ₑ) ≤ ENNReal.ofReal A)
    (hy : (∫⁻ p, ‖directional (0, 1) u p‖ₑ) ≤ ENNReal.ofReal A) :
    (∫⁻ p, ‖smooth u h p - u p‖ₑ) ≤ ENNReal.ofReal (2 * h * A) := by
  let μ := detectorMollifier h
  obtain ⟨prob,supp⟩ := detectorMollifier_probability hh
  let : IsProbabilityMeasure μ := prob
  have cu := su.continuous
  calc
    _ ≤ ∫⁻ p, ∫⁻ z, ‖u (p + z) - u p‖ₑ ∂μ := by
      apply lintegral_mono fun p => ?_
      have i : Integrable (fun z => u (p + z)) μ :=
        (integrable_const (μ := μ) (1 : ℝ)).mono'
          ((cu.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
          (ae_of_all _ fun _ => bd _)
      have e : smooth u h p - u p = ∫ z, u (p + z) - u p ∂μ := by
        rw [integral_sub i (integrable_const _),smooth_eq cu]
        simp [μ]
      rw [e]
      exact eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ z, ∫⁻ p, ‖u (p + z) - u p‖ₑ ∂volume ∂μ := by
      exact lintegral_lintegral_swap ((cu.measurable.comp (measurable_fst.add measurable_snd)).sub
        (cu.measurable.comp measurable_fst)).eNorm.aemeasurable
    _ ≤ ∫⁻ _z, ENNReal.ofReal (2 * h * A) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [supp] with z hz
      apply (translation su z).trans
      rw [show 2*h*A = h*A + h*A by ring,ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul hh.le]
      exact add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal hz.1) hx)
        (mul_le_mul' (ENNReal.ofReal_le_ofReal hz.2) hy)
    _ = _ := by simp


def Axis (v : Point) : Prop := v = (1, 0) ∨ v = (0, 1)

theorem smooth_incoming {u : Point → ℂ} (cu : Continuous u) {h c : ℝ} (hh : 0 < h)
    {w : ℂ} (inc : ∀ p : Point, p.1 ≤ c ∨ p.2 ≤ c → u p = w) :
    ∀ p : Point, p.1 ≤ c - h ∨ p.2 ≤ c - h → smooth u h p = w := by
  obtain ⟨prob,supp⟩ := detectorMollifier_probability hh
  let : IsProbabilityMeasure (detectorMollifier h) := prob
  intro p hp
  rw [smooth_eq cu]
  have eq : (fun z => u (p + z)) =ᵐ[detectorMollifier h] fun _ => w := by
    filter_upwards [supp] with z hz
    apply inc
    exact hp.imp (fun w => by simp only [Prod.fst_add]; linarith [(le_abs_self _).trans hz.1])
      (fun w => by simp only [Prod.snd_add]; linarith [(le_abs_self _).trans hz.2])
  rw [integral_congr_ae eq]
  simp

/-- Differentiate first on the original field, then on the smoothing kernel. -/
theorem smooth_derivatives :
    ∃ K ≥ (0 : ℝ), ∀ {h A : ℝ} {u : Point → ℂ}, 0 < h → 0 ≤ A → ContDiff ℝ 1 u →
      (∀ v, Axis v → (∫⁻ p, ‖directional v u p‖ₑ) ≤ ENNReal.ofReal A) →
      ∀ v, Axis v →
        (∫⁻ p, ‖directional v (smooth u h) p‖ₑ) ≤ ENNReal.ofReal A ∧
        ∀ w, Axis w → (∫⁻ p, ‖directional w (directional v (smooth u h)) p‖ₑ) ≤
          ENNReal.ofReal (A * (K / h)) := by
  obtain ⟨K,hK,bound⟩ := mollifier_norms
  refine ⟨K,hK,?_⟩
  intro h A u hh ha su grad v hv
  let k (p : Point) := (spatialMollifier h p : ℂ)
  have ck : ContDiff ℝ 1 k := Complex.ofRealCLM.contDiff.comp
    ((contDiff_spatialMollifier h).of_le (by simp))
  have sk : HasCompactSupport k := (compact_spatialMollifier hh).comp_left
    (g := fun x : ℝ => (x : ℂ)) (by simp)
  have cv := continuous_directional v su
  have dv : directional v (smooth u h) = spatialConvolution (directional v u) k :=
    (directional_convolve_kernel v su.continuous ck sk).trans
      (transfer_convolution_derivative v su ck sk).symm
  obtain ⟨mass,hx,hy⟩ := bound hh
  rw [dv]
  constructor
  · exact (spatialConvolution_mass_le cv.measurable ck.continuous.measurable).trans
      ((mul_le_mul' (grad v hv) mass).trans_eq (mul_one _))
  · intro w hw
    rw [directional_convolve_kernel w cv ck sk, ENNReal.ofReal_mul ha]
    apply (spatialConvolution_mass_le cv.measurable
      (continuous_directional w ck).measurable).trans
    apply mul_le_mul' (grad v hv)
    rcases hw with rfl | rfl
    · exact hx
    · exact hy


private theorem derivative_cost {A D b : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ D)
    (hb : 0 < b) (h1 : b ≤ 1) {ψ : Point → ℂ} (cs : ContDiff ℝ 2 ψ)
    (grad : ∀ v, Axis v → (∫⁻ p, ‖directional v ψ p‖ₑ) ≤ ENNReal.ofReal A ∧
      ∀ w, Axis w → (∫⁻ p, ‖directional w (directional v ψ) p‖ₑ) ≤ ENNReal.ofReal D) :
    (∫⁻ p, ENNReal.ofReal (tileDerivativeError 1 1 b ψ p)) ≤
      ENNReal.ofReal (64 * b * A + 48 * D) := by
  let X := directional (1, 0)
  let Y := directional (0, 1)
  have hx : Axis (1, 0) := Or.inl rfl
  have hy : Axis (0, 1) := Or.inr rfl
  obtain ⟨x,xx⟩ := grad _ hx
  obtain ⟨y,yy⟩ := grad _ hy
  have cd (v : Point) : ContDiff ℝ 1 (directional v ψ) :=
    (cs.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have point (p : Point) : tileDerivativeError 1 1 b ψ p ≤
      32 * b * (‖X ψ p‖ + ‖Y ψ p‖) +
      16 * (‖Y (X ψ) p‖ + ‖X (X ψ) p‖ + ‖Y (Y ψ) p‖) := by
    unfold tileDerivativeError
    dsimp only [X,Y,div_one,one_mul]
    have bx : b * ‖X ψ p‖ ≤ ‖X ψ p‖ := mul_le_of_le_one_left (norm_nonneg _) h1
    have by' : b * ‖Y ψ p‖ ≤ ‖Y ψ p‖ := mul_le_of_le_one_left (norm_nonneg _) h1
    have bb := mul_le_of_le_one_left
      (add_nonneg (norm_nonneg (X (X ψ) p)) (norm_nonneg (Y (Y ψ) p))) h1
    dsimp only [X,Y] at bx by' bb
    linarith only [mul_le_mul_of_nonneg_left bx hb.le,
      mul_le_mul_of_nonneg_left by' hb.le,bb]
  apply (lintegral_mono (fun p => ENNReal.ofReal_le_ofReal (point p))).trans
  have hX := (cd (1, 0)).continuous.measurable.eNorm
  have hY := (cd (0, 1)).continuous.measurable.eNorm
  have hxx := (continuous_directional (1, 0) (cd (1, 0))).measurable.eNorm
  have hyx := (continuous_directional (0, 1) (cd (1, 0))).measurable.eNorm
  conv_lhs => simp (disch := positivity) only [X,Y,ENNReal.ofReal_add,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 32*b),
    ENNReal.ofReal_mul (by norm_num : 0 ≤ (16:ℝ)),ofReal_norm]
  rw [lintegral_add_left (f := fun p => ENNReal.ofReal (32*b) * (‖X ψ p‖ₑ + ‖Y ψ p‖ₑ))
      (measurable_const.mul (hX.add hY)),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left hX,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left (f := fun p => ‖Y (X ψ) p‖ₑ + ‖X (X ψ) p‖ₑ) (hyx.add hxx),
    lintegral_add_left hyx]
  apply (add_le_add (mul_le_mul_right (add_le_add x y) _)
    (mul_le_mul_right (add_le_add (add_le_add (xx _ hy) (xx _ hx)) (yy _ hy)) _)).trans
  rw [← ENNReal.ofReal_add ha ha,← ENNReal.ofReal_add hd hd,
    ← ENNReal.ofReal_add (by positivity) hd,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 32*b),
    ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (16:ℝ)),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)


/-- At smoothing radius 1/b the first derivative cost is multiplied by b,
and the second derivative estimates gain the same factor. -/
theorem smooth_bounds :
    ∃ K > (0 : ℝ), ∃ S ≥ (0 : ℝ), ∀ {b A : ℝ} {u : Point → ℂ},
      0 < b → b ≤ 1 → 0 ≤ A → ContDiff ℝ 1 u → (∀ p, ‖u p‖ ≤ 1) →
      (∀ v, Axis v → (∫⁻ p, ‖directional v u p‖ₑ) ≤ ENNReal.ofReal A) →
      let ψ := smooth u (1 / b)
      ContDiff ℝ 2 ψ ∧ (∀ p, ‖ψ p‖ ≤ 1) ∧ (∀ p, ‖directional (1, 0) ψ p‖ ≤ S) ∧
      (∫⁻ p, ‖directional (0, 1) (directional (1, 0) ψ) p‖ₑ) ≤ ENNReal.ofReal (K*b*A) ∧
      (∫⁻ p, ENNReal.ofReal (tileDerivativeError 1 1 b ψ p)) ≤ ENNReal.ofReal (K*b*A) := by
  obtain ⟨S,hS,regular⟩ := exists_mollified_physical_bounds
  obtain ⟨K,hK,bound⟩ := smooth_derivatives
  refine ⟨64 + 49*K, by positivity,S,hS,?_⟩
  intro b A u hb h1 ha su bd grad ψ
  have hp : 0 < 1/b := by positivity
  have q := regular hp one_pos (by rw [one_mul]; exact (one_le_div hb).mpr h1)
    su.continuous bd
  simp only [inv_one,one_smul] at q
  obtain ⟨cs,bd',dx⟩ := q
  have deriv := bound hp ha su grad
  refine ⟨cs,bd',dx,?_,?_⟩
  · apply ((deriv (1, 0) (Or.inl rfl)).2 (0, 1) (Or.inr rfl)).trans
    apply ENNReal.ofReal_le_ofReal
    rw [one_div,div_inv_eq_mul]
    linarith only [mul_nonneg hb.le ha, show 0 ≤ K*b*A by positivity]
  · apply (derivative_cost ha (by positivity) hb h1 cs deriv).trans
    apply ENNReal.ofReal_le_ofReal
    rw [one_div,div_inv_eq_mul]
    linarith only [show 0 ≤ K*b*A by positivity]

end SquarePacking.WastedSpace.TwoOrientationBelow
