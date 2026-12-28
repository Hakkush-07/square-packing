module

public import SquarePacking.Finite.Interpolation.Angle
public import SquarePacking.Finite.Interpolation.Comparison
public import SquarePacking.Finite.Interpolation.Quadrature
public import SquarePacking.Finite.Interpolation.Ramp
public import SquarePacking.Finite.Interpolation.Steps
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Lower bounds by tapered interpolation

A single wall profile gives bounds between the integer extensions of a
cover. The hypotheses describe the two lifted tiles and cut estimates,
independently of the desired count. Decimal constants are exact.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology

namespace SquarePacking.Finite.Interpolation.Board

/-- The geometric input for one board and ramp width. -/
structure Geometry (b : Board) where
  cover : b.Cover
  compare : ∀ t, 0 < t → t ≤ 0.04 → b.Comparison cover t

variable {b : Board} {n : ℕ} {t : ℝ}

/-- An admissible contraction rules out even the endpoint side. -/
theorem tapered (h : b.Geometry) (ht : 0 < t) (hτ : t ≤ 0.04) (hn : b.price t < n) :
    b.side t < minimumSide n :=
  (h.compare t ht hτ).lower ht.le (by linarith) hn

/-- Every finite number of updates is valid. In particular no tolerance
or convergence assumption is needed for the four-step calculator. -/
theorem iterative (h : b.Geometry) (ht : 0 < t) (hτ : t ≤ 0.04) (hn : b.price t < n)
    (hu : (n : ℝ) < b.u) (i : ℕ) : b.side (b.iterate n t i) < minimumSide n := by
  obtain ⟨hp, hl, hc⟩ := b.iterate_spec ht (by linarith) hn hu i
  exact tapered h hp (hl.trans hτ) hc

/-- One step already dominates the chord in the mass-side plane. -/
theorem linear (h : b.Geometry) (wide : b.Wide) (ht : 0 < t) (hτ : t ≤ 0.04)
    (hn : b.price t < n) (hu : (n : ℝ) < b.u) :
    b.L - (b.u - n) / (b.u - b.price t) * (b.L - b.side t) < minimumSide n := by
  have ht' : t < 1 := by linarith
  obtain ⟨hp, hl, hc⟩ := b.improve ht ht' hn hu
  have hs := b.chord wide hp.le hl.le ht'
  rw [show b.step n t / t = (b.u - n) / (b.u - b.price t) by
    unfold step; exact mul_div_cancel_left₀ _ ht.ne'] at hs
  exact hs.trans_lt (tapered h hp (hl.le.trans hτ) hc)

/-- At equality with the original mass we need a strictly cheaper trial.
Take arbitrarily small positive contractions to recover the original side. -/
theorem endpoint (h : b.Geometry) (ht : 0 < t) (hτ : t ≤ 0.04)
    (hn : b.price t < n) (hu : b.u = n) : b.L ≤ minimumSide n := by
  have cont : ContinuousAt b.side 0 := by
    unfold side
    fun_prop (disch := norm_num)
  rw [← b.side_zero]
  apply le_of_tendsto (cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)]
    with s hs hst
  have hs' : 0 < s := hs
  have hst' : s < t := hst
  apply (tapered h hs' (hst'.le.trans hτ) _).le
  have neg : b.rate t < 0 := by
    rw [price] at hn
    exact neg_of_mul_neg_right (by linarith : t * b.rate t < 0) ht.le
  rw [price, hu]
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hs'
    ((b.rate_lt hs'.le hst' (by linarith)).trans neg))

/-- The tangent to the square of the affine bound at the trial cost has
slope at least one. Thus the same area correction holds for every integer
in the interval (price t, L² - d], including the original mass if integral. -/
theorem area_interval (h : b.Geometry) (wide : b.Wide) (ht : 0 < t) (hτ : t ≤ 0.04)
    {d : ℝ} (area : b.price t + d ≤ b.side t ^ 2)
    (slope : b.u - b.price t ≤ 2 * b.side t * (b.L - b.side t))
    (lo : b.price t < n) (hi : (n : ℝ) + d ≤ b.L ^ 2) :
    (n : ℝ) + d ≤ minimumSide n ^ 2 := by
  rcases lt_or_ge (n : ℝ) b.u with hu | hu
  · have gap := sub_pos.mpr (lo.trans hu)
    have side_lt_L := b.side_lt (s := 0) le_rfl ht (by linarith)
    rw [side_zero] at side_lt_L
    have hy : 0 < 2 * b.side t := pos_of_mul_pos_left (gap.trans_le slope)
      (sub_nonneg.mpr side_lt_L.le)
    have chord := linear h wide ht hτ lo hu
    rw [div_mul_eq_mul_div, sub_lt_comm, lt_div_iff₀ gap] at chord
    -- Multiply the tangent inequality by the positive difference of costs.
    have tangent : (n : ℝ) - b.price t ≤ 2 * b.side t * (minimumSide n - b.side t) := by
      apply le_of_mul_le_mul_right _ gap
      linarith only [mul_le_mul_of_nonneg_left slope (sub_nonneg.mpr lo.le),
        mul_lt_mul_of_pos_left chord hy]
    linarith only [tangent, area, sq_nonneg (minimumSide n - b.side t)]
  · have bound : b.L ≤ minimumSide n := by
      rcases hu.eq_or_lt with he | hl
      · exact endpoint h ht hτ lo he
      · exact h.cover.direct hl
    exact hi.trans (pow_le_pow_left₀ (b.W_pos.trans b.W_lt).le bound 2)

end SquarePacking.Finite.Interpolation.Board
