module

public import SquarePacking.SquareCovering.Construction.Parameters
public import SquarePacking.SquareCovering.Profile.Run
import SquarePacking.Transport.SectionGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Joining short pieces of a trapezoid -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Profile

open Construction

def wall (w v D : ℝ) : Region := fun x y =>
  0 ≤ x ∧ x ≤ w + v * y ∧ 0 ≤ y ∧ y ≤ D

theorem free {c : ℝ} {A : Set ℝ} {U : Region} (h : Build A c U) : Build univ c U := by
  obtain ⟨n,t,le,_,hit⟩ := h
  exact ⟨n,t,le,fun _ => mem_univ _,hit⟩

theorem swap {c : ℝ} {U : Region} (h : Build univ c U) :
    Build univ c (fun x y => U y x) := by
  obtain ⟨n,t,le,_,hit⟩ := h
  refine ⟨n, fun i => (t i).swapAxes, le, fun _ => mem_univ _, ?_⟩
  intro x y p
  obtain ⟨i, hi⟩ := hit y x p
  exact ⟨i, by rw [UnitSquare.closedTile_swapAxes]; exact hi⟩

variable {d w v : ℝ}

/-- A short piece costs at most a fixed multiple of `d²` beyond area.
The internal cuts are integral, so adjoining an upright rectangle to
a short piece does not accumulate any rounding cost. -/
theorem join_pieces {t C : ℝ} {D : ℕ} (hd : 2 ≤ d) (scale : t * d ^ 2 = 1)
    (hc : 0 ≤ C) (hv : 0 ≤ v) (hD : 0 < D)
    (piece : ∀ {u : ℝ} {n : ℕ}, w ≤ u → u ≤ w + v * D → 0 < n → (n : ℝ) ≤ d ^ 3 →
      Build univ (u * n + v * (n : ℝ) ^ 2 / 2 + C * d ^ 2) (wall u v n)) :
    Build univ (w * D + v * (D : ℝ) ^ 2 / 2 + C * (d ^ 2 + 2 * t * d * D)) (wall w v D) := by
  have dp : 0 < d := by linarith
  have tp : 0 < t := pos_of_mul_pos_left (by rw [scale]; norm_num : 0 < t * d ^ 2)
    (sq_nonneg _)
  have run (m : ℕ) (u : ℝ) (hm : 0 < m) (lo : w ≤ u) (up : u + v * m ≤ w + v * D) :
      Build univ (u * m + v * (m : ℝ) ^ 2 / 2 + C * (d ^ 2 + 2 * t * d * m)) (wall u v m) := by
    induction m using Nat.strong_induction_on generalizing u with
    | ind m ih =>
      have le : u ≤ w + v * D :=
        (le_add_of_nonneg_right (mul_nonneg hv (Nat.cast_nonneg m))).trans up
      rcases le_or_gt (m : ℝ) (d ^ 3) with small | big
      · refine (piece lo le hm small).mono ?_ (fun _ _ p => p)
        linarith only [show 0 ≤ C * t * d * m by positivity]
      let b := ⌊d ^ 3⌋₊
      have bl : (b : ℝ) ≤ d ^ 3 := Nat.floor_le (by positivity)
      have low : d ^ 3 ≤ 2 * b := by
        have one : (2 : ℝ) ≤ d ^ 3 := hd.trans (le_self_pow₀ (by linarith) (by decide))
        linarith only [one, show d ^ 3 < b + 1 from Nat.lt_floor_add_one _]
      have bp : 0 < b := by exact_mod_cast (show (0 : ℝ) < b by
        linarith only [low, pow_pos dp 3])
      have bm := Nat.cast_lt (α := ℝ) |>.mp (bl.trans_lt big)
      have l : (m - b : ℕ) < m := by omega
      have r := ih (m - b) l (u + v * b) (by omega)
        (by linarith only [lo, mul_nonneg hv (Nat.cast_nonneg b)]) (by
          rw [Nat.cast_sub bm.le]; linarith only [up])
      refine ((piece lo le bp bl).union (r.move 0 b)).mono ?_ ?_
      · rw [Nat.cast_sub bm.le]
        linarith only [mul_le_mul_of_nonneg_left low (show 0 ≤ C * t * d by positivity),
          congrArg (· * (C * d ^ 2)) scale]
      rintro x y ⟨x0,x1,y0,y1⟩
      rcases le_total y (b : ℝ) with a | a
      · exact Or.inl ⟨x0,x1,y0,a⟩
      right
      simp only [wall, sub_zero, Nat.cast_sub bm.le]
      exact ⟨x0, by linarith only [x1], sub_nonneg.mpr a, by linarith only [y1]⟩
  exact run D w hD le_rfl le_rfl

end SquarePacking.SquareCovering.Profile
