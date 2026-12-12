module

public import SquarePacking.Fourier.Rectangle

/-! # Fourier integration by parts at fractional boundary endpoints

Subtracting the mean character on each side gives a primitive vanishing at
both ends. The uncentered character contributes explicit area terms.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.Fourier

theorem norm_sideMean_le {m : ℤ} (hm : m ≠ 0) {a : ℝ} (ha : 0 < a) :
    ‖sideMean m a‖ ≤ 1 / (|(m : ℝ)| * a) := by
  rw [sideMean, norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le, ← div_div]
  exact div_le_div_of_nonneg_right (norm_integerPrimitive_le hm _) ha.le

theorem norm_sidePrimitive_le {m : ℤ} (hm : m ≠ 0) {a x : ℝ} (ha : 0 < a)
    (hx : x ∈ Icc 0 a) : ‖sidePrimitive m a x‖ ≤ 2 / |(m : ℝ)| := by
  apply (norm_sub_le ..).trans
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1]
  calc
    _ ≤ 1 / |(m : ℝ)| + a * (1 / (|(m : ℝ)| * a)) := add_le_add (norm_integerPrimitive_le hm _)
      (mul_le_mul hx.2 (norm_sideMean_le hm ha) (norm_nonneg _) ha.le)
    _ = _ := by field_simp; norm_num

/-- The background on the original real rectangle has only area terms. The
two side means exhibit the exact additional terms at fractional endpoints. -/
theorem real_rectangle_background_identity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m n : ℤ)
    {C ψ : Point → ℂ} (hc : ContDiff ℝ 1 C) (hs : ContDiff ℝ 2 ψ) :
    let X := directional (1, 0)
    let Y := directional (0, 1)
    let P (p : Point) := sidePrimitive m a p.1
    let Q (p : Point) := sidePrimitive n b p.2
    let I (g : Point → ℂ) := ∫ p in rect a b, g p
    I (fun p => C p * ψ p * mode n p.2 * mode m p.1) =
      I (fun p => P p * (Y C p * X ψ p + C p * Y (X ψ) p) * Q p) -
      I (fun p => X C p * ψ p * mode n p.2 * P p) -
      sideMean n b * I (fun p => P p * C p * X ψ p) +
      sideMean m a * (sideMean n b * I (fun p => C p * ψ p) -
        I (fun p => (Y C p * ψ p + C p * Y ψ p) * Q p)) :=
  rectangle_background_identity_with_means ha.le hb.le m n hc hs

/-- Quantitative control of the additional area terms at fractional endpoints.
Only the average of each first derivative across the perpendicular side appears.
All integrals on the right are on the finite packing rectangle. -/
theorem real_rectangle_background_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {m n : ℤ}
    (hm : m ≠ 0) (hn : n ≠ 0) {C ψ : Point → ℂ} (hc : ContDiff ℝ 1 C) (hs : ContDiff ℝ 2 ψ)
    (hC : ∀ p, ‖C p‖ ≤ 1) (hψ : ∀ p, ‖ψ p‖ ≤ 1) {S : ℝ} (hS : 0 ≤ S)
    (hx : ∀ p, ‖directional (1, 0) ψ p‖ ≤ S) :
    let I (f : Point → ℝ) := ∫ p in rect a b, f p
    let X := directional (1, 0)
    let Y := directional (0, 1)
    let u := 1 / |(m : ℝ)|
    let v := 1 / |(n : ℝ)|
    ‖∫ p in rect a b, C p * ψ p * mode n p.2 * mode m p.1‖ ≤
      4 * u * v * I (fun p => ‖Y C p‖ * S + ‖Y (X ψ) p‖) + 2 * u * I (fun p => ‖X C p‖) +
      2 * u * v / b * I (fun p => ‖X ψ p‖) + u * v +
      2 * u * v / a * I (fun p => ‖Y C p‖ + ‖Y ψ p‖) := by
  intro I X Y u v
  let J (f : Point → ℂ) := ∫ p in rect a b, f p
  let P (p : Point) := sidePrimitive m a p.1
  let Q (p : Point) := sidePrimitive n b p.2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hP (p : Point) (hp : p ∈ rect a b) : ‖P p‖ ≤ 2 * u :=
    (norm_sidePrimitive_le hm ha hp.1).trans_eq (by dsimp [u]; ring)
  have hQ (p : Point) (hp : p ∈ rect a b) : ‖Q p‖ ≤ 2 * v :=
    (norm_sidePrimitive_le hn hb hp.2).trans_eq (by dsimp [v]; ring)
  have cp : Continuous P := (continuous_sidePrimitive m a).comp continuous_fst
  have cq : Continuous Q := (continuous_sidePrimitive n b).comp continuous_snd
  have dx : ContDiff ℝ 1 (X ψ) :=
    (hs.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have dy : ContDiff ℝ 1 (Y ψ) :=
    (hs.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have dxy : Continuous (Y (X ψ)) := (dx.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have cx : Continuous (X C) := (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have cy : Continuous (Y C) := (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have dom {F : Point → ℂ} {g : Point → ℝ} {c : ℝ} (cf : Continuous F) (cg : Continuous g)
      (h : ∀ p ∈ rect a b, ‖F p‖ ≤ c * g p) : ‖J F‖ ≤ c * I g := by
    change ‖∫ p in rect a b, F p‖ ≤ c * ∫ p in rect a b, g p
    rw [← integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
      (cf.norm.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
      ((cg.const_mul c).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
      (measurableSet_Icc.prod measurableSet_Icc) h)
  have hfirst : ‖J (fun p => P p * (Y C p * X ψ p + C p * Y (X ψ) p) * Q p)‖ ≤
      4 * u * v * I (fun p => ‖Y C p‖ * S + ‖Y (X ψ) p‖) := by
    apply dom ((cp.mul ((cy.mul dx.continuous).add (hc.continuous.mul dxy))).mul cq)
      ((cy.norm.mul_const S).add dxy.norm)
    intro p hp
    simp only [Pi.mul_apply, Pi.add_apply, norm_mul]
    have hd : ‖Y C p * X ψ p + C p * Y (X ψ) p‖ ≤ ‖Y C p‖ * S + ‖Y (X ψ) p‖ :=
      (norm_add_le (Y C p * X ψ p) (C p * Y (X ψ) p)).trans (by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hx p) (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) (hC p)))
    calc
      _ ≤ (2 * u) * (‖Y C p‖ * S + ‖Y (X ψ) p‖) * (2 * v) :=
        mul_le_mul (mul_le_mul (hP p hp) hd (norm_nonneg _) (by positivity)) (hQ p hp)
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hsecond : ‖J (fun p => X C p * ψ p * mode n p.2 * P p)‖ ≤
      2 * u * I (fun p => ‖X C p‖) := by
    apply dom (((cx.mul hs.continuous).mul ((continuous_mode _).comp continuous_snd)).mul cp)
      cx.norm
    intro p hp
    simp only [Pi.mul_apply, Function.comp_apply, norm_mul, norm_mode, mul_one]
    rw [mul_comm (2 * u)]
    exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (hψ p)) (hP p hp)
      (norm_nonneg _) (norm_nonneg _)
  have hthird : ‖J (fun p => P p * C p * X ψ p)‖ ≤ 2 * u * I (fun p => ‖X ψ p‖) := by
    apply dom ((cp.mul hc.continuous).mul dx.continuous) dx.continuous.norm
    intro p hp
    simp only [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (norm_nonneg _) (hC p)).trans
      (hP p hp)) (norm_nonneg _)
  have hfourth : ‖J (fun p => (Y C p * ψ p + C p * Y ψ p) * Q p)‖ ≤
      2 * v * I (fun p => ‖Y C p‖ + ‖Y ψ p‖) := by
    apply dom (((cy.mul hs.continuous).add (hc.continuous.mul dy.continuous)).mul cq)
      (cy.norm.add dy.continuous.norm)
    intro p hp
    simp only [Pi.mul_apply, Pi.add_apply]
    rw [norm_mul, mul_comm (2 * v)]
    apply mul_le_mul ((norm_add_le ..).trans ?_) (hQ p hp) (norm_nonneg _) (by positivity)
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (hψ p))
      (mul_le_of_le_one_left (norm_nonneg _) (hC p))
  have hmass : ‖J (fun p => C p * ψ p)‖ ≤ a * b := by
    have h := norm_setIntegral_le_of_norm_le_const_ae (μ := volume) (s := rect a b)
      (f := fun p => C p * ψ p) (C := 1)
      (by rw [Packing.volume_rect ha.le]; exact ENNReal.ofReal_lt_top)
      (ae_of_all _ fun p => by rw [norm_mul]; exact (mul_le_of_le_one_right
        (norm_nonneg _) (hψ p)).trans (hC p))
    simpa only [one_mul, Measure.real_def, Packing.volume_rect ha.le,
      ENNReal.toReal_ofReal (mul_nonneg ha.le hb.le)] using h
  have hm' : ‖sideMean m a‖ ≤ u / a := (norm_sideMean_le hm ha).trans_eq (by dsimp [u]; ring)
  have hn' : ‖sideMean n b‖ ≤ v / b := (norm_sideMean_le hn hb).trans_eq (by dsimp [v]; ring)
  have iden := real_rectangle_background_identity ha hb m n hc hs
  dsimp only at iden
  rw [iden]
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_sub_le ..) le_rfl).trans
  apply (add_le_add (add_le_add (norm_sub_le ..) le_rfl) le_rfl).trans
  simp only [norm_mul]
  have hm0 : ‖sideMean n b * J (fun p => C p * ψ p)‖ ≤ v / b * (a * b) := by
    rw [norm_mul]
    exact mul_le_mul hn' hmass (norm_nonneg _) (by positivity)
  apply (add_le_add (add_le_add (add_le_add hfirst hsecond)
    (mul_le_mul hn' hthird (norm_nonneg _) (by positivity)))
    (mul_le_mul hm' ((norm_sub_le ..).trans (add_le_add hm0 hfourth))
      (norm_nonneg _) (by positivity))).trans_eq
  generalize I (fun p => ‖Y C p‖ * S + ‖Y (X ψ) p‖) = c
  field_simp [ha.ne', hb.ne']
  ring

end SquarePacking.Fourier
