module

public import SquarePacking.SquareCovering.Rigidity.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A small diagonal moment forces loss in one of the two axial phases -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

open Fourier
open scoped ComplexConjugate

private theorem rotate (u : ℂ) : ∃ a : ℂ, ‖a‖ = 1 ∧ (a * u).re = ‖u‖ := by
  by_cases e : u = 0
  · exact ⟨1, norm_one, by simp [e]⟩
  have p := norm_pos_iff.mpr e
  refine ⟨conj u / ‖u‖, by simp [p.ne'], ?_⟩
  rw [div_mul_eq_mul_div, Complex.conj_mul', sq,
    mul_div_cancel_right₀ _ (show (‖u‖ : ℂ) ≠ 0 by exact_mod_cast p.ne')]
  simp

private theorem unit_error {u : ℂ} (h : ‖u‖ = 1) : ‖u - 1‖ ^ 2 = 2 - 2 * u.re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq, h]
  simp
  ring

private theorem phase_pair {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    2 * u.re + 2 * v.re ≤ 3 + (u * v).re := by
  have le : ‖u * v - 1‖ ≤ ‖v - 1‖ + ‖u - 1‖ := by
    rw [show u * v - 1 = u * (v - 1) + (u - 1) by ring]
    exact (norm_add_le ..).trans_eq (by rw [norm_mul, hu, one_mul])
  have sq : ‖u * v - 1‖ ^ 2 ≤ 2 * ‖v - 1‖ ^ 2 + 2 * ‖u - 1‖ ^ 2 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) le 2, sq_nonneg (‖v - 1‖ - ‖u - 1‖)]
  rw [unit_error (by rw [norm_mul, hu, hv, one_mul] : ‖u * v‖ = 1),
    unit_error hv, unit_error hu] at sq
  linarith only [sq]

variable {n m : ℕ} {t : Fin n → UnitSquare} {L M s u : ℝ} {z : Point}

private theorem phases (a b : Fin n → ℂ) (w : Fin n → ℝ)
    (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1) (hw : ∀ i, 0 ≤ w i)
    (mass : ∑ i, w i = 1) :
    2 * ‖∑ i, a i * w i‖ + 2 * ‖∑ i, b i * w i‖ ≤
      3 + ‖∑ i, (a i * b i) * w i‖ := by
  obtain ⟨x, hx, ex⟩ := rotate (∑ i, a i * w i)
  obtain ⟨y, hy, ey⟩ := rotate (∑ i, b i * w i)
  have each (i : Fin n) :
      2 * (x * (a i * w i)).re + 2 * (y * (b i * w i)).re ≤
        3 * w i + (x * y * (a i * b i * w i)).re := by
    have e := phase_pair (by rw [norm_mul, hx, ha, one_mul] : ‖x * a i‖ = 1)
      (by rw [norm_mul, hy, hb, one_mul] : ‖y * b i‖ = 1)
    rw [← mul_assoc x, ← mul_assoc y,
      show x * y * (a i * b i * w i) = x * a i * (y * b i) * w i by ring]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at *
    linarith only [mul_le_mul_of_nonneg_right e (hw i)]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum, mass, mul_one,
    ex, ey] at sum
  apply sum.trans
  apply add_le_add le_rfl
  exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_mul, hx, hy, one_mul, one_mul])

def horizontal (q : UnitSquare) := mode 1 (q.center.1 - 1 / 2)
def vertical (q : UnitSquare) := mode 1 (q.center.2 - 1 / 2)

def phaseAverage (t : Fin n → UnitSquare) (L : ℝ) (ψ : Point → ℝ) (a : UnitSquare → ℂ) :=
  ∑ i, a (t i) * (∫ p in owned t L i, ψ p : ℝ)

theorem phaseAverage_le (c : Covers t (rect L L)) {ψ : Point → ℝ}
    (hi : Integrable ψ) (nn : ∀ p, 0 ≤ ψ p) (mass : (∫ p, ψ p) = 1)
    {a : UnitSquare → ℂ} (ha : ∀ q, ‖a q‖ = 1) :
    ‖phaseAverage t L ψ a‖ ≤ 1 := by
  apply (norm_sum_le ..).trans
  simp_rw [norm_mul, ha, one_mul, Complex.norm_real, Real.norm_of_nonneg
    (integral_nonneg (μ := volume.restrict (owned t L _)) nn)]
  rw [c.integral_owned (fun _ => hi.integrableOn)]
  exact (setIntegral_le_integral hi (ae_of_all _ nn)).trans_eq mass

theorem WindowBounds.detect (w : WindowBounds t L z m) (c : Covers t (rect L L))
    (hz : z ∈ interiorBand t L u m) (hm : 4 ≤ (m : ℝ))
    {ψ : Point → ℝ} (hi : Integrable ψ) (nn : ∀ p, 0 ≤ ψ p) (mass : (∫ p, ψ p) = 1)
    (h : TestBounds (fun p => ψ p) M s) (hs : 0 ≤ s) (scale : s * m = 1)
    (supp : tsupport (fun p => (ψ p : ℂ)) ⊆ Metric.closedBall z ((m : ℝ) / 2))
    {C : ℝ} (hc : 1 ≤ C) (size : M * m ^ 2 ≤ C)
    (wide : 4000000 * C ≤ u * m) (small : 4000000 * C * u ≤ 1) :
    1 ≤ 4 * (1 - ‖phaseAverage t L ψ horizontal‖) +
      4 * (1 - ‖phaseAverage t L ψ vertical‖) := by
  have sum : (∑ i, ∫ p in owned t L i, ψ p) = 1 := by
    rw [c.integral_owned (fun _ => hi.integrableOn),
      setIntegral_eq_integral_of_forall_compl_eq_zero, mass]
    intro p hp
    by_contra ne
    have e : (ψ p : ℂ) ≠ 0 := by exact_mod_cast ne
    exact hp (window_inside hz (ball_inside (by linarith only [hm]) (supp (subset_tsupport _ e))))
  have d := w.moment_small c hz hm h hs scale supp hc size wide small
  simp only [moment, centerMode, planeMode, Int.cast_one, integral_complex_ofReal] at d
  have v := phases (fun i => vertical (t i)) (fun i => horizontal (t i))
    (fun i => ∫ p in owned t L i, ψ p) (fun _ => norm_mode ..) (fun _ => norm_mode ..)
    (fun _ => integral_nonneg nn) sum
  unfold phaseAverage horizontal vertical at *
  linarith only [v, d]

end Rigidity

end SquarePacking.SquareCovering
