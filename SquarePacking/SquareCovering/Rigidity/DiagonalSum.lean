module

public import SquarePacking.SquareCovering.Rigidity.DiagonalTile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing the diagonal error over a regular window -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

open Fourier

variable {n m : ℕ} {t : Fin n → UnitSquare} {L M s : ℝ} {z : Point} {ψ : Point → ℂ}

private theorem deviations {S : Finset (Fin n)} {x : Fin n → ℝ}
    (h : ∑ i ∈ S, (x i) ^ 2 ≤ 35) (hm : 1 ≤ (m : ℝ))
    (count : (S.card : ℝ) ≤ (2 * (m : ℝ)) ^ 2 + 1) :
    ∑ i ∈ S, |x i| ≤ 20 * m := by
  have pos := zero_lt_one.trans_le hm
  have each (i : Fin n) (_ : i ∈ S) :
      2 * (m : ℝ) * |x i| ≤ (m : ℝ) ^ 2 * x i ^ 2 + 1 := by
    have a := sq_nonneg (m * |x i| - 1)
    rw [sub_sq, mul_pow, sq_abs] at a
    linarith only [a]
  have total := Finset.sum_le_sum each
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, mul_one] at total
  apply le_of_mul_le_mul_left _ pos
  linarith only [total, count, mul_le_mul_of_nonneg_left h (sq_nonneg (m : ℝ)),
    one_le_pow₀ hm (n := 2)]

/-- The error for the whole window scales as `1 + m r + m² r³` times
the height bound. The test has inverse length `s = 1/m`. -/
theorem WindowBounds.diagonal_sum (w : WindowBounds t L z m)
    (h : TestBounds ψ M s) (hs : 0 ≤ s) (scale : s * m = 1) (hm : 1 ≤ (m : ℝ))
    {S : Finset (Fin n)} (inside : ∀ i ∈ S, (t i).closedTile ⊆ window z m) :
    let r := meshTilt t L z
    ‖(∑ i ∈ S, ∫ p in (t i).closedTile, diagonal ψ p) + r ^ 2 •
        ∑ i ∈ S, response ψ (t i)‖ ≤
      M * (160000 + 360 * m * r + 44000 * m ^ 2 * r ^ 3) := by
  intro r
  have hr : 0 ≤ r := (meshTilt_range t L z).1
  have second := w.angles S inside
  have num := w.count S inside
  have first := deviations second hm num
  have count : (S.card : ℝ) ≤ 5 * (m : ℝ) ^ 2 := by
    linarith only [num, one_le_pow₀ hm (n := 2)]
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum fun i _ => h.tile hs hr (t i)).trans
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ h.pos
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]
  have b := mul_le_mul_of_nonneg_right count
    (by positivity : 0 ≤ 8800 * r ^ 3 + 64 * r * s + 80 * s ^ 2)
  have eq : (m : ℝ) ^ 2 * s ^ 2 = 1 := by rw [mul_comm, ← mul_pow, scale, one_pow]
  linarith only [second, mul_le_mul_of_nonneg_left first hr, b, eq,
    congrArg (fun x : ℝ => x * m * r) scale]

/-- Any part of the cover omitted by the first-owner convention
contributes at most the local excess times the height bound. -/
theorem remainder_bill (c : Covers t (rect L L)) (w : WindowBounds t L z m)
    {U : Finset (Fin n)} (inside : ∀ i ∈ U, (t i).closedTile ⊆ window z m) :
    ∑ i ∈ U, volume.real (remainder t L i) ≤ 1 := by
  let T (i : Fin n) := (remainder t L i).indicator (1 : Point → ℝ)
  have hi (i : Fin n) : Integrable (T i) :=
    (integrable_indicator_iff (measurable_remainder t L i)).mpr
      (integrableOn_const (ne_top_of_le_ne_top (by simp)
        (measure_mono (show remainder t L i ⊆ (t i).closedTile from sdiff_subset))))
  have eq (i : Fin n) (e : i ∈ U) :
      volume.real (remainder t L i) = ∫ p in window z m, T i p := by
    have sub : remainder t L i ⊆ window z m := sdiff_subset.trans (inside i e)
    rw [← integral_indicator_one (measurable_remainder t L i)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp =>
      indicator_of_notMem (fun e => hp (sub e)) _)).symm
  rw [Finset.sum_congr rfl eq]
  apply (Finset.sum_le_univ_sum_of_nonneg fun i =>
    integral_nonneg (show ∀ p, 0 ≤ T i p from indicator_nonneg fun _ _ => zero_le_one)).trans
  rw [← integral_finsetSum _ (fun i _ => (hi i).integrableOn)]
  have b := w.excess
  simp_rw [c.density_eq] at b
  exact b

end Rigidity

end SquarePacking.SquareCovering
