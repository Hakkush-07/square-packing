module

public import SquarePacking.Finite.Goebel.Average
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Upper estimates for every phase of a family of parallel stacks

We include both endpoints. The periodic quadratic potential controls
the accumulated error from rounding both ends of every interval.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel.Bands

private def potential (x : ℝ) := Int.fract x * (1 - Int.fract x)
private def errorTerm (x : ℝ) := 1 / 2 - Int.fract x

private theorem step_bound (x : ℝ) {b : ℝ} (bp : 0 < b) :
    2 * b * errorTerm x ≤ b ^ 2 + potential (x + b) - potential x := by
  let d := ⌊x + b⌋ - ⌊x⌋
  have dp : 0 ≤ d := sub_nonneg.mpr (Int.floor_mono (by linarith))
  have wrap : 0 ≤ (d : ℝ) * (2 * Int.fract (x + b) + d - 1) := by
    rcases eq_or_lt_of_le dp with eq | pos
    · simp [← eq]
    have one : (1 : ℝ) ≤ d := by exact_mod_cast (show (1 : ℤ) ≤ d by omega)
    exact mul_nonneg (by linarith) (by linarith [Int.fract_nonneg (x + b)])
  unfold d Int.fract at wrap
  unfold errorTerm potential Int.fract
  push_cast at wrap
  linarith only [wrap]

private theorem errors (n : ℕ) (x : ℝ) {b : ℝ} (bp : 0 < b) :
    2 * b * (∑ j ∈ Finset.range n, errorTerm (x - ((j : ℝ) + 1) * b)) ≤
      (n : ℝ) * b ^ 2 + 1 / 4 := by
  let f (j : ℕ) := potential (x - (j : ℝ) * b)
  have bound (j : ℕ) : 2 * b * errorTerm (x - ((j : ℝ) + 1) * b) ≤ b ^ 2 + (f j - f (j + 1)) := by
    have tmp := step_bound (x - ((j : ℝ) + 1) * b) bp
    rw [show x - ((j : ℝ) + 1) * b + b = x - (j : ℝ) * b by ring] at tmp
    unfold f
    rw [Nat.cast_succ]
    linarith
  have total := Finset.sum_le_sum (s := Finset.range n) (fun j _ => bound j)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub', Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at total
  have lo : 0 ≤ f n :=
    mul_nonneg (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one _).le)
  have hi : f 0 ≤ 1 / 4 := by
    simp only [f, Nat.cast_zero, zero_mul, sub_zero, potential]
    nlinarith [sq_nonneg (Int.fract x - 1 / 2)]
  linarith only [total, lo, hi]

private theorem count_closed {a b : ℝ} (le : a ≤ b) :
    ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) = (b - a) + errorTerm b + errorTerm (-a) := by
  have ok : 0 ≤ ⌊b⌋ + 1 - ⌈a⌉ := by
    have h := Int.ceil_le_floor_add_one a
    have g := Int.floor_mono le
    omega
  rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg ok]
  unfold errorTerm Int.fract
  rw [Int.floor_neg]
  push_cast
  ring

/-- Closed intervals with common centre and ends moving inward by b.
The estimate holds for every shift t, including a point of discontinuity. -/
theorem stack_rounding (n : ℕ) (X t : ℝ) {b : ℝ} (bp : 0 < b)
    (wide : 2 * n * b ≤ X) :
    (∑ j ∈ Finset.range n,
      ((Finset.Icc ⌈((j : ℝ) + 1) * b + t⌉ ⌊X - ((j : ℝ) + 1) * b + t⌋).card : ℝ)) ≤
      n * X - n * ((n : ℝ) + 1) * b + n * b + 1 / (4 * b) := by
  have split (j : ℕ) (hj : j ∈ Finset.range n) :
      ((Finset.Icc ⌈((j : ℝ) + 1) * b + t⌉ ⌊X - ((j : ℝ) + 1) * b + t⌋).card : ℝ) =
        (X - 2 * ((j : ℝ) + 1) * b) + errorTerm (X + t - ((j : ℝ) + 1) * b) +
          errorTerm (-t - ((j : ℝ) + 1) * b) := by
    have sub : (j : ℝ) + 1 ≤ n := by exact_mod_cast (show j + 1 ≤ n from Finset.mem_range.mp hj)
    rw [count_closed (by linarith only [wide, mul_le_mul_of_nonneg_right sub bp.le] :
      ((j : ℝ) + 1) * b + t ≤ X - ((j : ℝ) + 1) * b + t)]
    ring_nf
  have mean (m : ℕ) : ∑ j ∈ Finset.range m, (X - 2 * ((j : ℝ) + 1) * b) =
      m * X - m * ((m : ℝ) + 1) * b := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
  rw [Finset.sum_congr rfl split, Finset.sum_add_distrib, Finset.sum_add_distrib, mean]
  apply le_of_mul_le_mul_left _ (show 0 < 2 * b by positivity)
  have div : 4 * b * (1 / (4 * b)) = 1 := mul_one_div_cancel (by positivity)
  linarith only [errors n (X + t) bp, errors n (-t) bp, div]

/-- A rectangular band with a common stack lattice, allowing spare height. -/
structure StackBand (W H c s : ℝ) where
  q : ℕ
  shift : ℝ
  e : ℝ
  spare : 0 ≤ e
  height : H = q * c + s + e
  wide : q * s + c ≤ W

namespace StackBand

variable {W H c s : ℝ} (B : StackBand W H c s)

def capacity : ℝ :=
  ∑ j ∈ Finset.range B.q, ((Finset.Icc ⌈((j : ℝ) + 1) * (c * s) + B.shift⌉
    ⌊c * W + s * H - 1 - ((j : ℝ) + 1) * (c * s) + B.shift⌋).card : ℝ)

def loss : ℝ := W * H - B.capacity

private theorem width (cp : 0 < c) (sp : 0 < s) (unit : c ^ 2 + s ^ 2 = 1) :
    2 * B.q * (c * s) ≤ c * W + s * H - 1 := by
  linarith only [mul_le_mul_of_nonneg_left B.wide cp.le,
    congrArg (fun v => s * v) B.height, unit, mul_nonneg sp.le B.spare]

theorem refined (cp : 0 < c) (sp : 0 < s) (unit : c ^ 2 + s ^ 2 = 1) :
    s * W + B.e * (W - B.q * s) + B.q * c ^ 2 - 1 / (4 * (c * s)) ≤ B.loss := by
  have est := stack_rounding B.q (c * W + s * H - 1) B.shift (mul_pos cp sp) (B.width cp sp unit)
  unfold loss capacity
  linarith only [est, congrArg (fun v => (W - B.q * s) * v) B.height,
    congrArg (fun v : ℝ => B.q * v) unit]

theorem crude (cp : 0 < c) (sp : 0 < s) (unit : c ^ 2 + s ^ 2 = 1) (sc : s ≤ c) :
    s * W + B.e * (W - B.q * s) ≤ B.loss := by
  let X := c * W + s * H - 1
  have width : 2 * B.q * (c * s) ≤ X := B.width cp sp unit
  have ub (j : ℕ) (hj : j ∈ Finset.range B.q) :
      ((Finset.Icc ⌈((j : ℝ) + 1) * (c * s) + B.shift⌉
        ⌊X - ((j : ℝ) + 1) * (c * s) + B.shift⌋).card : ℝ) ≤
        X + 1 - 2 * ((j : ℝ) + 1) * (c * s) := by
    have sub : (j : ℝ) + 1 ≤ B.q := by exact_mod_cast (show j + 1 ≤ B.q from Finset.mem_range.mp hj)
    rw [count_closed (by linarith only [width, mul_le_mul_of_nonneg_right sub (mul_pos cp sp).le] :
      ((j : ℝ) + 1) * (c * s) + B.shift ≤ X - ((j : ℝ) + 1) * (c * s) + B.shift)]
    unfold errorTerm
    linarith only [Int.fract_nonneg (X - ((j : ℝ) + 1) * (c * s) + B.shift),
      Int.fract_nonneg (-(((j : ℝ) + 1) * (c * s) + B.shift))]
  have mean (m : ℕ) : ∑ j ∈ Finset.range m, (X + 1 - 2 * ((j : ℝ) + 1) * (c * s)) =
      m * (X + 1) - m * ((m : ℝ) + 1) * (c * s) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
  have est : B.capacity ≤ B.q * (X + 1) - B.q * ((B.q : ℝ) + 1) * (c * s) :=
    (Finset.sum_le_sum ub).trans_eq (mean _)
  unfold X at est
  unfold loss
  linarith only [est, congrArg (fun v => (W - B.q * s) * v) B.height,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg B.q) sp.le) (sub_nonneg.mpr sc)]

end StackBand

end SquarePacking.Goebel.Bands
