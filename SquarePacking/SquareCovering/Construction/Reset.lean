module

public import SquarePacking.SquareCovering.Construction.Lower
public import SquarePacking.SquareCovering.Construction.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Repeating the pair without drift in the width -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Construction

theorem Build.two {A : Set ℝ} (ha : 0 ∈ A) {h : ℝ} (hh : 0 ≤ h) :
    Build A (2 * (h + 1)) (box 2 h) := by
  have c := Build.upright ha (w := 2) (h := ⌊h⌋₊ + 1) (by decide) (by omega)
  refine c.mono (by push_cast; linarith only [Nat.floor_le hh]) ?_
  rintro x y ⟨hx, h₀, h₁⟩
  simp only [box, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  exact ⟨hx, h₀, h₁.trans (Nat.lt_floor_add_one h).le⟩

namespace Scale

variable (s : Scale)

def pair : Region := fun x y => 0 ≤ x ∧ x ≤ s.W + s.z * y ∧
  s.p * x ≤ y ∧ y ≤ 2 * s.R - 2 * s.p + s.p * x

theorem pair_cost : Build s.angles (2 * (s.N : ℝ) ^ 2 + s.N) s.pair := by
  refine (s.lower_cost.union (s.upper_cost.move 0 s.D)).mono (le_of_eq (by ring)) ?_
  rintro x y ⟨hx, right, lo, hi⟩
  rcases le_total y (s.D + s.q * x) with first | second
  · exact Or.inl ⟨hx, right, lo, first⟩
  · right
    simp only [upper, sub_zero, add_sub_cancel]
    exact ⟨hx, right, by linarith only [second], by linarith only [hi, s.step]⟩

/-- The same sloping lower cut is used on every remaining trapezoid. -/
def core (h : ℝ) : Region := fun x y =>
  0 ≤ x ∧ x ≤ s.W + s.z * y ∧ s.p * x ≤ y ∧ y ≤ h

/-- After a pair, two upright columns and the translated smaller core
cover all remaining points. -/
theorem extend {h c : ℝ} (hh : 0 ≤ h) (rest : Build s.angles c (s.core h)) :
    Build s.angles (2 * (s.N : ℝ) ^ 2 + s.N + (2 * h + 4) + c) (s.core (h + 2 * s.R)) := by
  have retired := (Build.two s.upright (add_nonneg hh (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    s.hp.le))).move 0 (2 * s.R - 2 * s.p)
  refine ((s.pair_cost.union retired).union (rest.move 2 (2 * s.R))).mono ?_ ?_
  · linarith only [s.p_small]
  rintro x y ⟨hx, right, lo, hi⟩
  rcases le_total y (2 * s.R - 2 * s.p + s.p * x) with pair | left
  · exact Or.inl (Or.inl ⟨hx, right, lo, pair⟩)
  rcases le_total x 2 with lt | gt
  · have pos := mul_nonneg s.hp.le hx
    exact Or.inl (Or.inr ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
  · exact Or.inr ⟨sub_nonneg.mpr gt, by linarith only [right, s.reset],
      by linarith only [left], by linarith only [hi]⟩

/-- A terminal sloping cut is covered one column at a time. A bounding
rectangle would pay for a triangle of order `p N²`. -/
theorem terminal {h : ℝ} (lo : (s.N : ℝ) ≤ h) (hi : h ≤ 4 * s.N) :
    Build s.angles ((s.N + 4 : ℝ) * (h + 1) - s.p * (s.N + 4) * (s.N + 3) / 2) (s.core h) := by
  let U (i : ℕ) : Region := fun x y =>
    i ≤ x ∧ x ≤ i + 1 ∧ s.p * i ≤ y ∧ y ≤ s.p * i + (h - s.p * i)
  have col (i : ℕ) (lt : i < s.N + 4) : Build s.angles (h + 1 + -s.p * i) (U i) := by
    have small := mul_le_mul_of_nonneg_right s.p_small (Nat.cast_nonneg i)
    have cmp : (i : ℝ) < s.N + 4 := by exact_mod_cast lt
    have pos : 0 ≤ h - s.p * i := by linarith only [small, cmp, lo, s.large]
    exact (Build.column s.upright i (s.p * i) pos).mono (le_of_eq (by ring)) (fun _ _ p => p)
  refine (Build.layers (s.N + 4) (h + 1) (-s.p) U col).mono ?_ ?_
  · push_cast
    exact le_of_eq (by ring)
  rintro x y ⟨hx, right, bot, top⟩
  have endx : x ≤ s.N + 4 := by
    linarith only [right, s.WN, mul_le_mul_of_nonneg_left (top.trans hi) s.hz.le, s.zN]
  obtain ⟨i, il, ir⟩ := grid_interval (by omega : 0 < s.N + 4) (x := x)
    ⟨hx, by push_cast; exact endx⟩
  exact ⟨i.val, i.isLt, il, ir, (mul_le_mul_of_nonneg_left il s.hp.le).trans bot,
    by linarith only [top]⟩

/-- The negative triangle cancels the cost of the initial sloping cut. -/
def charge (h : ℝ) := s.W * h + s.z * h ^ 2 / 2 - s.p * (s.N : ℝ) ^ 2 / 2 + 30 * s.N + 10 * s.r * h

private theorem terminal_le {h : ℝ} (lo : (s.N : ℝ) ≤ h) (hi : h ≤ 4 * s.N) :
    (s.N + 4 : ℝ) * (h + 1) - s.p * (s.N + 4) * (s.N + 3) / 2 ≤ s.charge h := by
  have hn := (Nat.cast_nonneg _).trans lo
  unfold charge W
  linarith only [hi, s.large, s.hp, mul_nonneg s.hp.le (Nat.cast_nonneg s.N),
    mul_nonneg s.hr.le hn, mul_nonneg s.hz.le (sq_nonneg h)]

theorem charge_step (h : ℝ) :
    2 * (s.N : ℝ) ^ 2 + s.N + (2 * h + 4) + s.charge h ≤ s.charge (h + 2 * s.R) := by
  have diff : s.charge (h + 2 * s.R) - s.charge h =
      2 * h + 2 * s.R * (s.N - s.r) + 20 * s.r * s.R := by
    unfold charge W
    linear_combination (2 * h + 2 * s.R) * s.reset
  have pay : 1 ≤ s.r * s.R := by
    rw [← s.reset]
    exact mul_le_mul_of_nonneg_right (by linarith [s.zp, s.hp, s.slack])
      ((Nat.cast_nonneg s.N).trans s.RN)
  have dr : 2 * s.R * (s.N - s.r) = 2 * (s.N : ℝ) ^ 2 + s.N - 2 * s.r * (s.N + s.R) := by
    unfold R
    ring
  linarith only [diff, pay, dr, mul_le_mul_of_nonneg_left s.RN s.hr.le]

/-- Induction only uses a height bound. No rounding accumulates across pairs. -/
theorem core_cost {h : ℝ} (lo : (s.N : ℝ) ≤ h) : Build s.angles (s.charge h) (s.core h) := by
  suffices aux : ∀ k : ℕ, ∀ t : ℝ, (s.N : ℝ) ≤ t → t ≤ k + 4 * s.N →
      Build s.angles (s.charge t) (s.core t) by
    exact aux ⌈h⌉₊ h lo (by linarith [Nat.le_ceil h, s.large])
  intro k
  induction k with
  | zero =>
    intro t ht hk
    rw [Nat.cast_zero, zero_add] at hk
    exact (s.terminal ht hk).mono (s.terminal_le ht hk) (fun _ _ p => p)
  | succ k ih =>
    intro t ht hk
    rcases le_or_gt t (4 * s.N) with small | large
    · exact (s.terminal ht small).mono (s.terminal_le ht small) (fun _ _ p => p)
    have ht' : (s.N : ℝ) ≤ t - 2 * s.R := by linarith [s.large, s.NR]
    have rest := ih (t - 2 * s.R) ht' (by push_cast at hk; linarith [s.RN, s.large])
    have step := (s.extend ((Nat.cast_nonneg _).trans ht') rest).mono
      (s.charge_step _) (fun _ _ p => p)
    simpa only [sub_add_cancel] using step

end Scale

end SquarePacking.SquareCovering.Construction
