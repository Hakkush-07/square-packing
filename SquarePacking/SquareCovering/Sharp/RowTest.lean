module

public import SquarePacking.SquareCovering.Rigidity.Vertical
import Mathlib.Tactic.Linarith

/-! # Retaining the quadratic coefficient in the stripe test -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering.Sharp

open Control Rigidity

variable {n : ℕ} {t : Fin n → UnitSquare} {L : ℝ} {f : Point → ℝ}

/-- Compare the loss polynomial by factoring the difference of fourth powers. -/
theorem fee_change (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (b : ℝ) (hb : b ∈ Icc (0 : ℝ) 1) :
    Stripe.fee a - Stripe.fee b ≤ 2 * |a ^ 2 - b ^ 2| := by
  have bound : 1 + a ^ 2 + b ^ 2 ≤ 4 := by
    linarith only [pow_le_one₀ ha.1 ha.2 (n := 2), pow_le_one₀ hb.1 hb.2 (n := 2)]
  unfold Stripe.fee
  linarith only [mul_le_mul_of_nonneg_left (le_abs_self (a ^ 2 - b ^ 2))
    (show 0 ≤ 1 + a ^ 2 + b ^ 2 by positivity),
    mul_le_mul_of_nonneg_right bound (abs_nonneg (a ^ 2 - b ^ 2))]

def rowCost (t : Fin n → UnitSquare) (L y : ℝ) :=
  ∫ x in Icc 0 L, Stripe.fee (meshTilt t L (x, y))

theorem rowCost_nonneg (t : Fin n → UnitSquare) (L y : ℝ) : 0 ≤ rowCost t L y :=
  integral_nonneg fun _ => Stripe.fee_nonneg _

theorem fee_bound (t : Fin n → UnitSquare) (L : ℝ) (p : Point) :
    Stripe.fee (meshTilt t L p) ∈ Icc (0 : ℝ) 1 :=
  ⟨Stripe.fee_nonneg _, (Stripe.fee_le (meshTilt_range t L p)).trans
    (pow_le_one₀ (meshTilt_range t L p).1 (meshTilt_range t L p).2)⟩

theorem fee_line (t : Fin n → UnitSquare) (L y : ℝ) :
    IntegrableOn (fun x => Stripe.fee (meshTilt t L (x, y))) (Icc 0 L) := by
  have m : Measurable fun x : ℝ => meshTilt t L (x, y) :=
    (measurable_meshTilt t L).comp (measurable_id.prodMk measurable_const)
  have mf : Measurable Stripe.fee := by unfold Stripe.fee; fun_prop
  apply IntegrableOn.of_bound measure_Icc_lt_top (mf.comp m).aestronglyMeasurable 1
  exact ae_of_all _ fun x => by
    rw [Function.comp_apply, Real.norm_of_nonneg (fee_bound t L (x, y)).1]
    exact (fee_bound t L _).2

theorem row_test (h : Control t L f) (c : Covers t (rect L L)) (hl : 0 < L)
    {ψ : ℝ → ℝ} {M : ℝ≥0} (lip : LipschitzWith M ψ) (b : ∀ y, ψ y ∈ Icc (0 : ℝ) 1) :
    let δ := (⌈L⌉₊ : ℝ) - L
    let E := (n : ℝ) - L ^ 2
    let F := ∫ p, f p
    IntegrableOn (fun y => rowCost t L y * ψ y) (Icc 0 L) ∧
    δ * (∫ y in Icc 0 L, ψ y) ≤ (∫ y in Icc 0 L, rowCost t L y * ψ y) +
      2 * E + 4 * F + 2 * δ * M * (L * F + E) := by
  intro δ E F
  have mf : Measurable Stripe.fee := by unfold Stripe.fee; fun_prop
  have err := h.weighted_compare c hl.le (show (0 : ℝ) ≤ 2 by norm_num) mf
    (fun a ha => ⟨Stripe.fee_nonneg a, Stripe.fee_le ha⟩) fee_change lip.continuous.measurable b
  let μ := (volume : Measure ℝ).restrict (Icc 0 L)
  let g (p : Point) := Stripe.fee (meshTilt t L p) * ψ p.2
  have ig : Integrable g (μ.prod μ) := by
    have m : Measurable g :=
      (mf.comp (measurable_meshTilt t L)).mul (lip.continuous.measurable.comp measurable_snd)
    refine Integrable.of_bound m.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    unfold g
    rw [Real.norm_of_nonneg (mul_nonneg (fee_bound t L p).1 (b p.2).1)]
    exact (mul_le_of_le_one_right (fee_bound t L p).1 (b p.2).2).trans (fee_bound t L p).2
  have eq : (fun y => ∫ x, g (x, y) ∂μ) = fun y => rowCost t L y * ψ y := by
    ext y
    dsimp only [g, rowCost, μ]
    rw [integral_mul_const]
  refine ⟨by rw [← eq]; exact ig.integral_prod_right, ?_⟩
  have bill := c.weighted_stripe_fee hl lip b
  have e : (∫ p in rect L L, g p) = ∫ y in Icc 0 L, rowCost t L y * ψ y := by
    rw [rect, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm g ig, eq]
  have hd : 0 ≤ δ := sub_nonneg.mpr (Nat.le_ceil _)
  have loss := mul_le_mul_of_nonneg_left (h.first hl.le c)
    (show 0 ≤ 2 * δ * M by positivity)
  unfold g at e
  unfold E δ F
  unfold δ at loss
  linarith only [err, bill, e, loss]

end SquarePacking.SquareCovering.Sharp
