module

public import SquarePacking.SquareCovering.Lower.Lines
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # First and second angular moments of all covering tiles -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace SquarePacking.SquareCovering

variable {n : ℕ} {t : Fin n → UnitSquare} {L : ℝ} {f : Point → ℝ}

theorem owned_finite (t : Fin n → UnitSquare) (L : ℝ) (i : Fin n) :
    volume (owned t L i) ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (measure_mono ((owned_subset t L i).trans inter_subset_right))

/-- The unowned parts can cost up to one per unit area. -/
theorem Covers.weight_le (c : Covers t (rect L L)) (hL : 0 ≤ L)
    (w : Fin n → ℝ) (hw : ∀ i, w i ≤ 1) (hf : Integrable f) (pos : ∀ p, 0 ≤ f p)
    (bound : ∀ᵐ p : Point, ∀ i, p ∈ owned t L i → w i ≤ f p) :
    ∑ i, w i ≤ (∫ p, f p) + (n - L ^ 2) := by
  have each (i : Fin n) : w i ≤ (∫ p in owned t L i, f p) +
      volume.real (remainder t L i) := by
    have comp := integral_mono_ae (integrableOn_const (C := w i) (owned_finite t L i))
      hf.integrableOn (by
        filter_upwards [ae_restrict_of_ae bound, ae_restrict_mem (measurable_owned t L i)]
          with p h hp
        exact h i hp)
    rw [setIntegral_const, smul_eq_mul] at comp
    have rem := mul_le_mul_of_nonneg_left (hw i) (measureReal_nonneg
      (μ := volume) (s := remainder t L i))
    have eq : volume.real (remainder t L i) = 1 - volume.real (owned t L i) := by
      rw [remainder, measureReal_sdiff ((owned_subset t L i).trans inter_subset_right)
        (measurable_owned t L i) (by simp)]
      simp [measureReal_def]
    rw [eq] at rem ⊢
    linarith only [comp, rem]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)).trans
  rw [Finset.sum_add_distrib, c.integral_owned (fun _ => hf.integrableOn),
    (c.integral_density hL).2.2]
  exact add_le_add_left (setIntegral_le_integral hf (ae_of_all _ pos)) _

theorem inclination_le_one (q : UnitSquare) : q.inclination ≤ 1 :=
  q.inclination_le.trans (by linarith [Real.pi_lt_four])

namespace Control

theorem first (h : Control t L f) (hL : 0 ≤ L) (c : Covers t (rect L L)) :
    ∑ i, (t i).inclination ≤ L * (∫ p, f p) + (n - L ^ 2) := by
  let u := (Icc 0 L).indicator (1 : ℝ → ℝ)
  have hi : Integrable u := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const measure_Icc_lt_top.ne)
  have w := c.weight_le hL (fun i => (t i).inclination) (fun _ => inclination_le_one _)
    (hi.mul_prod h.rows.1) (fun p =>
      mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (h.row_nonneg _)) (by
        filter_upwards [h.projections hL c] with p hp i hi
        obtain ⟨hr, ht⟩ := owned_subset t L i hi
        simpa only [u, indicator_of_mem hr.1, Pi.one_apply, one_mul] using (hp i ht).2)
  have eq : (∫ x, u x) = L := by
    unfold u
    rw [integral_indicator_one measurableSet_Icc, Real.volume_real_Icc, sub_zero, max_eq_left hL]
  rw [Measure.volume_eq_prod, integral_prod_mul, eq, h.rows.2] at w
  exact w

/-- At each point, bound one factor by the variation along its row and
the other by the variation along its column. Fubini separates the cost. -/
theorem second (h : Control t L f) (hL : 0 ≤ L) (c : Covers t (rect L L)) :
    ∑ i, (t i).inclination ^ 2 ≤ (∫ p, f p) ^ 2 + (n - L ^ 2) := by
  have w := c.weight_le hL (fun i => (t i).inclination ^ 2)
    (fun i => pow_le_one₀ (t i).inclination_nonneg (inclination_le_one _))
    (h.cols.1.mul_prod h.rows.1) (fun p => mul_nonneg (h.col_nonneg _) (h.row_nonneg _)) (by
      filter_upwards [h.projections hL c] with p hp i hi
      obtain ⟨a, b⟩ := hp i (owned_subset t L i hi).2
      exact (sq _).le.trans (mul_le_mul a b (t i).inclination_nonneg (h.col_nonneg _)))
  rw [Measure.volume_eq_prod, integral_prod_mul, h.cols.2, h.rows.2, ← sq] at w
  exact w

end Control

theorem angular_moments :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L : ℝ}, 1 ≤ L →
      Covers t (rect L L) →
      let E := (n : ℝ) - L ^ 2
      (∑ i, (t i).inclination) ≤ C * L * E ∧
      (∑ i, (t i).inclination ^ 2) ≤ C * (E + E ^ 2) := by
  obtain ⟨K, hk, bound⟩ := exists_control
  refine ⟨1 + K + K ^ 2, by positivity, fun {n t L} hl c => ?_⟩
  intro E
  have hL := zero_le_one.trans hl
  have he : 0 ≤ E := by simpa [E, sq] using c.area_le_card hL hL
  obtain ⟨f, h, cost⟩ := bound hL c
  change (∫ p, f p) ≤ K * E at cost
  constructor
  · apply (h.first hL c).trans
    change L * _ + E ≤ _
    linarith only [mul_le_mul_of_nonneg_left cost hL, mul_le_mul_of_nonneg_right hl he,
      mul_nonneg (mul_nonneg (sq_nonneg K) hL) he]
  · apply (h.second hL c).trans
    change _ ^ 2 + E ≤ _
    have b := pow_le_pow_left₀ (integral_nonneg h.nonneg) cost 2
    linarith only [b, sq_nonneg E, mul_nonneg hk.le (sq_nonneg E), mul_nonneg hk.le he,
      mul_nonneg (sq_nonneg K) he]

end SquarePacking.SquareCovering
