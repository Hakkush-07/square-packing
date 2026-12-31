module

public import SquarePacking.SquareCovering.Rigidity.Current
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transport of the squared modulus from an incoming wall -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

namespace Current

open scoped ComplexConjugate

variable {V : Point → ℂ} {G H r : Point → ℝ} {m L : ℝ}

/-- The coefficient H is free. A phase rotation, of any size, costs
nothing in the estimate for the modulus. The transverse derivative of
the velocity G is included in the error density. -/
def cost (V : Point → ℂ) (G H : Point → ℝ) (p : Point) :=
  2 * ‖fderiv ℝ V p (0, 1) + G p * fderiv ℝ V p (1, 0) + Complex.I * H p * V p‖ +
    |fderiv ℝ G p (1, 0)|

def power (V : Point → ℂ) (p : Point) := ‖V p‖ ^ 2

private theorem smooth_power (h : ContDiff ℝ 1 V) : ContDiff ℝ 1 (power V) := by
  have a := Complex.reCLM.contDiff.comp h
  have b := Complex.imCLM.contDiff.comp h
  unfold power
  simp_rw [Complex.sq_norm, Complex.normSq_apply]
  exact (a.mul a).add (b.mul b)

private theorem dpower (h : ContDiff ℝ 1 V) (p v : Point) :
    fderiv ℝ (power V) p v = 2 * (conj (V p) * fderiv ℝ V p v).re := by
  have a := Complex.reCLM.hasFDerivAt.comp p (h.differentiable one_ne_zero p).hasFDerivAt
  have b := Complex.imCLM.hasFDerivAt.comp p (h.differentiable one_ne_zero p).hasFDerivAt
  have eq : power V = (Complex.reCLM ∘ V) * (Complex.reCLM ∘ V) +
      (Complex.imCLM ∘ V) * (Complex.imCLM ∘ V) := by
    funext x
    simp [power, Complex.sq_norm, Complex.normSq_apply]
  rw [eq, ((a.mul a).add (b.mul b)).fderiv]
  simp [Complex.mul_re]
  ring

theorem power_bound (h : ContDiff ℝ 1 V) (g : ContDiff ℝ 1 G) (H : Point → ℝ)
    (p : Point) (v : ‖V p‖ ≤ 1) :
    |fderiv ℝ (G * power V) p (1, 0) + fderiv ℝ (power V) p (0, 1)| ≤ cost V G H p := by
  let R := fderiv ℝ V p (0, 1) + G p * fderiv ℝ V p (1, 0) + Complex.I * H p * V p
  have eq : fderiv ℝ (G * power V) p (1, 0) + fderiv ℝ (power V) p (0, 1) =
      2 * (conj (V p) * R).re + power V p * fderiv ℝ G p (1, 0) := by
    rw [fderiv_mul (g.differentiable one_ne_zero p)
      ((smooth_power h).differentiable one_ne_zero p)]
    simp [dpower h, R, Complex.mul_re, Complex.mul_im]
    ring
  have b : |(conj (V p) * R).re| ≤ ‖R‖ := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) v
  rw [eq]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg (show 0 ≤ power V p from sq_nonneg _)]
  exact add_le_add (mul_le_mul_of_nonneg_left b (by norm_num))
    (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) v))

/-- Section coordinates are (transverse position, distance along the
transport direction). All estimates concern the same smoothed field. -/
structure Flow (L m : ℝ) (V : Point → ℂ) (G H : Point → ℝ) : Prop where
  smooth : ContDiff ℝ 1 V
  drift : ContDiff ℝ 1 G
  bounded : ∀ p, ‖V p‖ ≤ 1
  incoming : ∀ x ∈ Ioo m (L - m), V (x, -2 * m) = 1
  edges : ∀ y, V (-m, y) = 0 ∧ V (L + m, y) = 0
  finite : Integrable (cost V G H)

theorem Flow.section_loss (h : Flow L m V G H) (hm : 0 < m) {y : ℝ}
    (hy : y ∈ Ioo m (L - m)) :
    (∫ x in Ioo m (L - m), 1 - power V (x, y)) ≤ 4 * m + ∫ p, cost V G H p := by
  let a : Point := (-m, -2 * m)
  let b : Point := (L + m, y)
  let J := Ioo m (L - m)
  let S := Icc (-m) (L + m)
  let T := G * power V
  let D (p : Point) := fderiv ℝ T p (1, 0) + fderiv ℝ (power V) p (0, 1)
  have w := smooth_power h.smooth
  have t : ContDiff ℝ 1 T := h.drift.mul w
  have ct : Continuous D :=
    ((t.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
      ((w.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have ab : -m ≤ L + m := by linarith only [hy.1, hy.2, hm]
  have le : a ≤ b := ⟨ab, by change -2 * m ≤ y; linarith only [hy.1, hm]⟩
  have di : IntegrableOn D (Icc a b) := ct.continuousOn.integrableOn_compact isCompact_Icc
  have eq := integral_divergence_prod_Icc_of_hasFDerivAt_of_le T (power V)
    (fderiv ℝ T) (fderiv ℝ (power V)) a b le t.continuous.continuousOn w.continuous.continuousOn
    (fun p _ => (t.differentiable one_ne_zero p).hasFDerivAt)
    (fun p _ => (w.differentiable one_ne_zero p).hasFDerivAt) di
  have left (z : ℝ) : T (-m, z) = 0 := by simp [T, power, (h.edges z).1]
  have right (z : ℝ) : T (L + m, z) = 0 := by simp [T, power, (h.edges z).2]
  change (∫ p in Icc a b, D p) = _ at eq
  simp only [a, b, left, right, intervalIntegral.integral_zero, add_zero, sub_zero,
    intervalIntegral.integral_of_le ab, ← integral_Icc_eq_integral_Ioc] at eq
  have bd : ‖∫ p in Icc a b, D p‖ ≤ ∫ p, cost V G H p := by
    have comp (p : Point) : ‖D p‖ ≤ cost V G H p := by
      rw [Real.norm_eq_abs]
      exact power_bound h.smooth h.drift H p (h.bounded p)
    exact (norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on di.norm h.finite.integrableOn measurableSet_Icc
        (fun p _ => comp p)).trans (setIntegral_le_integral h.finite
          (ae_of_all _ fun p => (norm_nonneg _).trans (comp p))))
  rw [eq, Real.norm_eq_abs] at bd
  have sub : J ⊆ S := fun x e => ⟨by linarith [e.1], by linarith [e.2]⟩
  have ci (z : ℝ) : IntegrableOn (fun x => power V (x, z)) S :=
    (w.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
      isCompact_Icc
  have enter : volume.real J ≤ ∫ x in S, power V (x, -2 * m) := by
    have e : (∫ x in J, power V (x, -2 * m)) = volume.real J := by
      rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (1 : ℝ))
        (fun x hx => by rw [power, h.incoming x hx, norm_one, one_pow]),
        setIntegral_const, smul_eq_mul, mul_one]
    exact e.symm.le.trans (setIntegral_mono_set (ci _) (ae_of_all _ fun x =>
      sq_nonneg ‖V (x, -2 * m)‖) (ae_of_all _ sub))
  have cap : (∫ x in J, 1 - power V (x, y)) ≤ ∫ x in S, 1 - power V (x, y) :=
    setIntegral_mono_set ((integrableOn_const measure_Icc_lt_top.ne).sub (ci y))
      (ae_of_all _ fun x => sub_nonneg.mpr
        (pow_le_one₀ (norm_nonneg _) (h.bounded (x, y)))) (ae_of_all _ sub)
  apply cap.trans
  rw [integral_sub (integrableOn_const measure_Icc_lt_top.ne) (ci _),
    setIntegral_const, smul_eq_mul, mul_one]
  have diff : volume.real S ≤ volume.real J + 4 * m := by
    rw [Real.volume_real_Icc, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr ab)]
    linarith only [le_max_left (L - m - m) (0 : ℝ)]
  linarith only [diff, enter, (abs_le.mp bd).1]

end Current

end Rigidity

end SquarePacking.SquareCovering
