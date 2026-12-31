module

public import SquarePacking.SquareCovering.Lower.TileTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The weighted covering inequality and the first excess lower bound -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

variable {n : ℕ} {t : Fin n → UnitSquare} {L : ℝ}

/-- Nonnegative tests can be summed over the full tiles. The excess
costs at most the supremum of the test on the unowned parts times `E`. -/
theorem Covers.integral_bounds (c : Covers t (rect L L)) (hl : 0 ≤ L)
    {g : Point → ℝ} {B : ℝ} (m : Measurable g) (b : ∀ p, g p ∈ Icc (0 : ℝ) B) :
    (∫ p in rect L L, g p) ≤ ∑ i, ∫ p in (t i).closedTile, g p ∧
    (∑ i, ∫ p in (t i).closedTile, g p) ≤
      (∫ p in rect L L, g p) + B * (n - L ^ 2) := by
  have hi (i) := Stripe.on_tile (t i) m b
  have eq := c.integral_owned (f := g)
    (fun i => (hi i).mono_set ((owned_subset t L i).trans inter_subset_right))
  rw [← eq, ← (c.integral_density hl).2.2, Finset.mul_sum, ← Finset.sum_add_distrib]
  constructor
  · exact Finset.sum_le_sum fun i _ => setIntegral_mono_set (hi i) (ae_of_all _ fun p => (b p).1)
      (ae_of_all _ fun _ hp => (owned_subset t L i hp).2)
  · refine Finset.sum_le_sum fun i _ => ?_
    have sub : remainder t L i ⊆ (t i).closedTile := sdiff_subset
    have bound := setIntegral_mono_on ((hi i).mono_set sub)
      (integrableOn_const (C := B) (ne_top_of_le_ne_top (by simp) (measure_mono sub)))
      (measurable_remainder t L i) (fun p _ => (b p).2)
    rw [setIntegral_const, smul_eq_mul] at bound
    have rem : (∫ p in remainder t L i, g p) =
        (∫ p in (t i).closedTile, g p) - ∫ p in owned t L i, g p :=
      setIntegral_sdiff (measurable_owned t L i) (hi i)
        ((owned_subset t L i).trans inter_subset_right)
    linarith only [bound, rem]

/-- The one-sided stripe inequality for a variable row weight. Neither
coefficient depends on the distance above the previous integer. -/
theorem Covers.weighted_stripe_fee (c : Covers t (rect L L)) (hl : 0 < L)
    {ψ : ℝ → ℝ} {M : ℝ≥0} (lip : LipschitzWith M ψ) (b : ∀ y, ψ y ∈ Icc (0 : ℝ) 1) :
    let δ := (⌈L⌉₊ : ℝ) - L
    δ * (∫ y in Icc 0 L, ψ y) ≤ (n - L ^ 2) +
      (∑ i, Stripe.fee (t i).inclination * ∫ p in (t i).closedTile, ψ p.2) +
      2 * δ * M * (∑ i, (t i).inclination) := by
  intro δ
  obtain ⟨r, hr, h, gap, price⟩ := Stripe.parameters hl
  have lo := (c.integral_bounds hl.le (Stripe.measurable_test r lip.continuous)
    (Stripe.test_range hr b)).1
  have hi := (c.integral_bounds hl.le (g := fun p => ψ p.2)
    (lip.continuous.measurable.comp measurable_snd) (fun p => b p.2)).2
  have test :
      (∫ p in rect L L, Stripe.test r ψ p) = (⌈L⌉₊ : ℝ) * ∫ y in Icc 0 L, ψ y := by
    unfold rect Stripe.test
    rw [Measure.volume_eq_prod, setIntegral_prod_mul, price]
  have base : (∫ p in rect L L, ψ p.2) = L * ∫ y in Icc 0 L, ψ y := by
    have eq := setIntegral_prod_mul (μ := volume) (ν := volume)
      (fun _ : ℝ => (1 : ℝ)) ψ (Icc 0 L) (Icc 0 L)
    simpa only [rect, Measure.volume_eq_prod, one_mul, setIntegral_const, smul_eq_mul,
      mul_one, Real.volume_real_Icc, sub_zero, max_eq_left hl.le] using eq
  have bound := lo.trans (Finset.sum_le_sum fun i _ => Stripe.tile_fee hr h lip b (t i))
  simp only [test, add_mul, one_mul, Finset.sum_add_distrib, ← Finset.mul_sum, gap] at bound
  rw [base] at hi
  unfold δ
  linarith only [bound, hi]

theorem Covers.weighted_stripe (c : Covers t (rect L L)) (hl : 0 < L)
    {ψ : ℝ → ℝ} {M : ℝ≥0} (lip : LipschitzWith M ψ) (b : ∀ y, ψ y ∈ Icc (0 : ℝ) 1) :
    let δ := (⌈L⌉₊ : ℝ) - L
    δ * (∫ y in Icc 0 L, ψ y) ≤ (n - L ^ 2) +
      (∑ i, (t i).inclination ^ 2 * ∫ p in (t i).closedTile, ψ p.2) +
      2 * δ * M * (∑ i, (t i).inclination) := by
  intro δ
  apply (c.weighted_stripe_fee hl lip b).trans
  exact add_le_add_left (add_le_add_right (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (Stripe.fee_tile (t i))
      (integral_nonneg fun _ => (b _).1)) _) _

/-- In particular, a constant row weight has no Lipschitz loss. -/
theorem Covers.stripe (c : Covers t (rect L L)) (hl : 0 < L) :
    L * (⌈L⌉₊ - L) ≤ (n - L ^ 2) + ∑ i, (t i).inclination ^ 2 := by
  have b := c.weighted_stripe hl (LipschitzWith.const (1 : ℝ))
    (fun _ => ⟨zero_le_one, le_rfl⟩)
  have unit (i : Fin n) : (∫ _ in (t i).closedTile, (1 : ℝ)) = 1 := by
    simp [measureReal_def]
  have seg : (∫ _ in Icc 0 L, (1 : ℝ)) = L := by
    simp [Real.volume_real_Icc, max_eq_left hl.le]
  simpa only [unit, seg, NNReal.coe_zero, mul_zero, zero_mul, add_zero, mul_one,
    mul_comm L] using b

/-- A first lower bound for the minimum excess, including arbitrary
rotations. This uses only the angular moments and the constant row test. -/
theorem excess_quadratic_lower :
    ∃ C > (0 : ℝ), ∀ {b : ℕ∞} {L : ℝ}, 1 ≤ b → 1 ≤ L →
      L * (⌈L⌉₊ - L) ≤ C * (excess b L + excess b L ^ 2) := by
  obtain ⟨C, hc, moments⟩ := angular_moments
  refine ⟨C + 1, by positivity, fun {b L} hb hl => ?_⟩
  obtain ⟨t, c, _⟩ := number_attained hb L
  have test := c.stripe (zero_lt_one.trans_le hl)
  have energy := (moments hl c).2
  unfold excess
  linarith only [test, energy, sq_nonneg ((number b L : ℝ) - L ^ 2)]

end SquarePacking.SquareCovering
