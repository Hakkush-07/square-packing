module

public import SquarePacking.Deficiency.WallSequence.Remainder
public import SquarePacking.Deficiency.WallSequence.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparing the actual displacement charges with the power estimates -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WallPrice

namespace Price

local notation "↑ₑ" => ENNReal.ofReal

theorem plus {a b : ℝ} {u v : ℝ≥0∞} (pa : 0 ≤ a) (pb : 0 ≤ b)
    (ha : u ≤ ↑ₑ a) (hb : v ≤ ↑ₑ b) : u + v ≤ ↑ₑ (a + b) := by
  rw [ENNReal.ofReal_add pa pb]
  exact add_le_add ha hb

theorem times {a b : ℝ} {u v : ℝ≥0∞} (pa : 0 ≤ a)
    (ha : u ≤ ↑ₑ a) (hb : v ≤ ↑ₑ b) : u * v ≤ ↑ₑ (a * b) := by
  rw [ENNReal.ofReal_mul pa]
  exact mul_le_mul' ha hb

theorem twice {a : ℝ} {u : ℝ≥0∞} (ha : u ≤ ↑ₑ a) : 2 * u ≤ ↑ₑ (2 * a) :=
  times (by norm_num) (by simp) ha

theorem thrice {a : ℝ} {u : ℝ≥0∞} (ha : u ≤ ↑ₑ a) : 3 * u ≤ ↑ₑ (3 * a) :=
  times (by norm_num) (by simp) ha

theorem potential_bound {x ω w C B n : ℝ} {m : ℕ} (px : 0 < x)
    (slow : 1 / ω ≤ x ^ (1 / 24 : ℝ)) (nw : 0 ≤ w) (waste : w ≤ x)
    (cnt : n ≤ x ^ (11 / 2 : ℝ)) (hc : C ≤ x ^ (1 / 24 : ℝ))
    (hb : B ≤ x ^ (1 / 24 : ℝ)) (steps : depth x ≤ m) :
    let e := x ^ (-1 / 3 : ℝ)
    let v := x ^ (-1 / 8 : ℝ)
    let U := x ^ (1 / 9 : ℝ)
    (↑ₑ (C * U * w) + ↑ₑ ((ω * e)⁻¹) * ↑ₑ (16 * n / x ^ 4 + B * x ^ 2 * v)) /
      (2 * m) ≤ ↑ₑ (potential x) := by
  intro e v U
  have d : 0 < depth x := by unfold depth; positivity
  have ep : 0 < e := by unfold e; positivity
  have vp : 0 < v := by unfold v; positivity
  have up : 0 < U := by unfold U; positivity
  unfold potential
  dsimp only
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_ofNat]
  apply ENNReal.div_le_div
  · apply plus (by positivity) (by positivity)
    · exact ENNReal.ofReal_le_ofReal (by gcongr)
    apply times (by positivity)
    · apply ENNReal.ofReal_le_ofReal
      rw [← one_div, ← div_div]
      exact div_le_div_of_nonneg_right slow ep.le
    exact ENNReal.ofReal_le_ofReal (by gcongr)
  · apply mul_le_mul_right
    simpa using ENNReal.ofReal_le_ofReal steps

theorem movement_bound {s F x w C V : ℝ} {flux : ℝ≥0∞}
    (ps : 0 < s) (pf : 0 < F) (px : 0 < x) (nw : 0 ≤ w) (waste : w ≤ x)
    (hc : C ≤ x ^ (1 / 24 : ℝ)) (hv : V ≤ x ^ (1 / 24 : ℝ)) :
    let δ := x ^ (-1 / 12 : ℝ)
    let u := x ^ (-1 / 6 : ℝ)
    let U := x ^ (1 / 9 : ℝ)
    let e := x ^ (-1 / 3 : ℝ)
    let d := e ^ 2
    let h := s ^ 4 / d
    let cap := 2 * (1 / s ^ 2) * e
    flux ≤ ↑ₑ (h * (F * x)) →
    (↑ₑ (C * U * w) + ↑ₑ cap * flux) +
      (↑ₑ (2 * (2 * δ * h)) + ↑ₑ (2 * (2 * (1 / d * u)))) * ↑ₑ (V * w) ≤
      ↑ₑ (movement s F x) := by
  intro δ u U e d h cap cost
  unfold movement
  dsimp only
  apply plus (by positivity) (by positivity)
  · exact plus (by positivity) (by positivity) (ENNReal.ofReal_le_ofReal (by gcongr))
      (times (by positivity) le_rfl cost)
  exact times (by positivity) (plus (by positivity) (by positivity) le_rfl le_rfl)
    (ENNReal.ofReal_le_ofReal (by gcongr))

theorem sides_bound {s F x : ℝ} {flux vol : ℝ≥0∞}
    (ps : 0 < s) (pf : 0 < F) (px : 0 < x) (size : vol ≤ ↑ₑ (radius x)) :
    let δ := x ^ (-1 / 12 : ℝ)
    let e := x ^ (-1 / 3 : ℝ)
    let h := s ^ 4 / e ^ 2
    let cap := 2 * (1 / s ^ 2) * e
    flux ≤ ↑ₑ (h * (F * x)) →
    ↑ₑ cap * flux + ↑ₑ cap * (2 * ↑ₑ (2 * δ * |h|) * vol) ≤ ↑ₑ (sides s F x) := by
  intro δ e h cap cost
  have ph : 0 < h := by unfold h e; positivity
  have pr : 0 < radius x := by unfold radius; positivity
  rw [abs_of_pos ph]
  unfold sides
  dsimp only
  exact plus (by positivity) (by positivity) (times (by positivity) le_rfl cost)
    (times (by positivity) le_rfl (times (by positivity) (twice le_rfl) size))

end Price

end SquarePacking.Deficiency.WallSequence
