module

public import SquarePacking.SquareCovering.Construction.Ends
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two bands with one common choice of orientations -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Construction

namespace Scale

variable (s : Scale)

/-- Round the number of central stacks down and leave the remainder
to the right end. Its extra width is strictly less than `β`. -/
theorem stacks_fit {X H : ℝ} (wide : 2 * s.W + s.z * H + s.β ≤ X) :
    ∃ (J : ℕ) (w : ℝ), 0 < J ∧ s.W ≤ w ∧ w ≤ s.W + 2 ∧
      X = s.W + J * s.β + w + s.z * H := by
  let t := (X - 2 * s.W - s.z * H) / s.β
  have ht : 1 ≤ t := (le_div_iff₀ s.hb).mpr (by linarith only [wide])
  have hj : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
  have lo := (le_div_iff₀ s.hb).mp (Nat.floor_le (zero_le_one.trans ht))
  have hi := (div_lt_iff₀ s.hb).mp (Nat.lt_floor_add_one t)
  exact ⟨⌊t⌋₊, X - s.W - ⌊t⌋₊ * s.β - s.z * H, hj, by linarith only [lo],
    by linarith only [hi, s.b_two], by ring⟩

/-- The central parallelogram has excess exactly `J z`. Each trapezoid
uses the same three directions, even after the half turn. -/
theorem band {X H : ℝ} {m : ℕ} (hh : 0 ≤ H) (hm : 0 < m)
    (height : s.β * H + s.z = m) (wide : 2 * s.W + s.z * H + s.β ≤ X) :
    Build s.angles (X * H + X * s.z + 200 * s.N + 20 * s.r * H) (box X H) := by
  obtain ⟨J, w, hJ, lo, hi, fit⟩ := s.stacks_fit wide
  have left := s.end_cost le_rfl (by linarith) hh
  have mid := Build.stacks s.down s.hz.le s.hb s.sq s.W 0 hJ hm height.le
  have right := (s.end_cost lo hi hh).halfTurn X H
  refine ((left.union mid).union right).mono ?_ ?_
  · have jx : (J : ℝ) ≤ X := by
      linarith only [fit, mul_le_mul_of_nonneg_left s.bs.le (Nat.cast_nonneg J),
        s.Wpos, lo, mul_nonneg s.hz.le hh]
    rw [← height]
    linarith only [congrArg (· * H) fit, mul_le_mul_of_nonneg_right jx s.hz.le]
  rintro x y ⟨⟨hx, xX⟩, hy, yH⟩
  rcases le_total (x - s.z * y) s.W with a | b
  · exact Or.inl (Or.inl ⟨hx, by linarith only [a], hy, yH⟩)
  rcases le_total (x - s.z * y) (s.W + J * s.β) with c | d
  · exact Or.inl (Or.inr ⟨⟨b, c⟩, hy, by simpa only [zero_add] using yH⟩)
  · exact Or.inr ⟨sub_nonneg.mpr xX, by linarith only [fit, d],
      sub_nonneg.mpr yH, sub_le_self _ hy⟩

/-- The upper band spans the full side. The second band is turned
through a quarter turn and covers the remaining strip to the right of the grid. -/
theorem board {H : ℝ} {G m : ℕ} (hg : 0 < G) (hh : 0 ≤ H) (hm : 0 < m)
    (height : s.β * H + s.z = m) (wide : 2 * s.W + s.z * H + s.β ≤ G) :
    Build s.angles ((G + H) ^ 2 + 2 * (G + H) * s.z + 400 * s.N + 40 * s.r * H)
      (box (G + H) (G + H)) := by
  have base := Build.upright s.upright hg hg
  have top := (s.band (X := G + H) hh hm height (by linarith only [wide, hh])).move 0 G
  have right := (s.band hh hm height wide).turn (G + H) 0
  refine ((base.union top).union right).mono ?_ ?_
  · linarith only [mul_nonneg hh s.hz.le]
  rintro x y ⟨⟨hx, xS⟩, hy, yS⟩
  rcases le_total (G : ℝ) y with a | b
  · exact Or.inl (Or.inr ⟨by simpa only [sub_zero, mem_Icc] using And.intro hx xS,
      sub_nonneg.mpr a, by linarith only [yS]⟩)
  rcases le_total x (G : ℝ) with c | d
  · exact Or.inl (Or.inl ⟨⟨hx, c⟩, hy, b⟩)
  · exact Or.inr ⟨by simpa only [sub_zero, mem_Icc] using And.intro hy b,
      sub_nonneg.mpr xS, by linarith only [d]⟩

end Scale

end SquarePacking.SquareCovering.Construction
