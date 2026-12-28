module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ClockMesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The full short-arc coefficient with a prescribed error
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real

/-- Choose the mesh before choosing the excess waste. An arbitrary
short width t can lie strictly inside n mesh cells. -/
theorem arc_mesh {a t τ S : ℝ} (pa : 0 < a) (pt : 0 < t) (pτ : 0 < τ) (ps : 0 < S) :
    ∃ m n : ℕ, ∃ ε > (0 : ℝ), ε ≤ τ ∧ ε ≤ 1 ∧ 0 < m ∧ 0 < n ∧ 1 ≤ m * a ∧
      t / n + m * ε ≤ 1 / m ∧ m * ε ≤ τ / 4 ∧
      (n : ℝ) - m * t ≤ m * τ / (2 * S) := by
  obtain ⟨m,large⟩ := exists_nat_gt (max (1 / a) (2 * S / τ))
  obtain ⟨l,r⟩ := max_lt_iff.mp large
  have pm := lt_trans (by positivity) l
  let n := ⌊m * t⌋₊ + 1
  have a' : (m : ℝ) * t < n := by simpa [n] using Nat.lt_floor_add_one ((m : ℝ) * t)
  have pn := lt_trans (by positivity) a'
  have gap : 0 < 1 / (m : ℝ) - t / n := sub_pos.mpr
    ((div_lt_div_iff₀ pn pm).mpr (by linarith))
  let ε := min (min τ 1) (min ((1 / m - t / n) / m) (τ / 4 / m))
  have pe : 0 < ε := by unfold ε; positivity
  obtain ⟨b,c⟩ := le_min_iff.mp (show ε ≤ min (min τ 1)
    (min ((1 / m - t / n) / m) (τ / 4 / m)) from le_rfl)
  have s := (le_div_iff₀' pm).mp (c.trans (min_le_left ..))
  refine ⟨m,n,ε,pe,b.trans (min_le_left ..),b.trans (min_le_right ..),by exact_mod_cast pm,
    by exact_mod_cast pn,((div_lt_iff₀ pa).mp l).le,by linarith,
    (le_div_iff₀' pm).mp (c.trans (min_le_right ..)),?_⟩
  apply le_trans (b := (1 : ℝ))
  · unfold n
    push_cast
    linarith [Nat.floor_le (show 0 ≤ (m : ℝ) * t by positivity)]
  rw [le_div_iff₀ (by positivity),one_mul]
  exact ((div_lt_iff₀ pτ).mp r).le

theorem arc_bound {m n : ℕ} {l u x h t τ ε S : ℝ} {D : ℝ → ℝ} {U : Set ℝ}
    (pm : 0 < m) (pn : 0 < n) (pe : 0 < ε) (pτ : 0 < τ) (ps : 0 < S)
    (small : t / n + m * ε ≤ 1 / m) (ne : m * ε ≤ τ / 4)
    (margin : (n : ℝ) - m * t ≤ m * τ / (2 * S))
    (px : 0 < x) (big : 8 * n ≤ τ * x ^ 12) (sh : |h| ≤ x ^ 12)
    (lu : l ≤ u) (length : u - l ≤ S * x ^ 24)
    (md : Measurable D) (nd : ∀ z, 0 ≤ D z) (mu : MeasurableSet U)
    (cost : volume U ≤ ENNReal.ofReal (ε * x ^ 24))
    (step : ∀ z ∈ Icc l u, z ∉ U →
      ∃ k : ℤ, |D (z + h) - D z - (1 / (m : ℝ) + k)| ≤ ε) :
    volume {z ∈ Icc l u | D z < t} ≤ ENNReal.ofReal (t * (u - l) + τ * x ^ 24) := by
  have pm' : 0 < (m : ℝ) := by exact_mod_cast pm
  have pn' : 0 < (n : ℝ) := by exact_mod_cast pn
  have fee : (n : ℝ) * (u - l + 2 * m * |h|) + m * (m * (ε * x ^ 24)) ≤
      m * (t * (u - l) + τ * x ^ 24) := by
    have a := mul_le_mul_of_nonneg_right margin (sub_nonneg.mpr lu)
    have b := mul_le_mul_of_nonneg_left length (by positivity : 0 ≤ m * τ / (2 * S))
    rw [show m * τ / (2 * S) * (S * x ^ 24) = m * τ * x ^ 24 / 2 by field_simp] at b
    have c := mul_le_mul_of_nonneg_right ne (by positivity : 0 ≤ (m : ℝ) * x ^ 24)
    have d := mul_le_mul_of_nonneg_right big (by positivity : 0 ≤ (m : ℝ) * x ^ 12)
    have g := mul_le_mul_of_nonneg_left sh (by positivity : 0 ≤ (n : ℝ) * m)
    linarith only [a,b,c,d,g]
  have h₀ := clock_arc pm pn pe.le small md nd mu step
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast] at h₀
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr pm').ne'
    ENNReal.ofReal_ne_top).mp
  apply h₀.trans
  apply le_trans (add_le_add le_rfl (mul_le_mul_right (mul_le_mul_right cost _) _))
  have len : 0 ≤ u - l := sub_nonneg.mpr lu
  rw [← ENNReal.ofReal_mul pn'.le,← ENNReal.ofReal_mul pm'.le,
    ← ENNReal.ofReal_mul pm'.le,← ENNReal.ofReal_mul pm'.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal fee

end SquarePacking.WastedSpace.SharpWaste.Gap
