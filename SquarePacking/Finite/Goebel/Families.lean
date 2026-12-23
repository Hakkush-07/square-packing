module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tile counts and waste in the three Göbel families

The side and count are those of the catalogue formulas. A layer uses
the integer part of the actual side, including for a longer strip that
crosses the next integer. This file only concerns the arithmetic of the
families, including the comparison of standard strips at a common side.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel

open Real

def stripFloor (k : ℕ) : ℕ := ⌊((k : ℝ) - 2) * √2⌋₊

def stripCount (k : ℕ) : ℕ := k ^ 2 - k + 3 + stripFloor k

/-- Side and tile count, closed under adding upright rows and columns. -/
inductive Family : ℝ → ℕ → Prop where
  | staircase (a b : ℕ) (ha : 1 ≤ a) (h : |(a : ℝ) - b / √2| < 1) :
      Family (a + 1 + b / √2) (2 * a * (a + 1) + b ^ 2)
  | standard (k : ℕ) (hk : 2 ≤ k) : Family (k + √2 / 2) (stripCount k)
  | longer (k : ℕ) (hk : 2 ≤ k) :
      Family (2 + (stripFloor k + 2) / √2) (stripCount k + 1)
  | layer {L : ℝ} {n : ℕ} (base : Family L n) : Family (L + 1) (n + 2 * ⌊L⌋₊ + 1)

/-- The waste of an unextended staircase differs from the side by a
quadratic in the offset between the two grids. -/
theorem staircase_waste (a b : ℕ) :
    let L : ℝ := a + 1 + b / √2
    let t : ℝ := a - b / √2
    L ^ 2 - ((2 * a * (a + 1) + b ^ 2 : ℕ) : ℝ) = L - t * (t + 1) := by
  dsimp
  push_cast
  have h : ((b : ℝ) / √2) ^ 2 = (b : ℝ) ^ 2 / 2 := by
    rw [div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-- At positive excess, the fractional part exceeds one half and
the excess is bounded by an affine function of the integer part. -/
def ExcessBound (L : ℝ) (n : ℕ) : Prop :=
  let m := ⌊L⌋₊
  let x := L - m
  0 ≤ L ∧ (m ^ 2 < n → 1 / 2 < x ∧ (n : ℝ) - (m : ℝ) ^ 2 < (2 * x - 1) * m + 1 / 2)

private theorem staircase_bound {a b : ℕ} (ha : 1 ≤ a) (h : |(a : ℝ) - b / √2| < 1) :
    ExcessBound (a + 1 + b / √2) (2 * a * (a + 1) + b ^ 2) := by
  let L : ℝ := a + 1 + b / √2
  let m := ⌊L⌋₊
  let x := L - m
  let t : ℝ := a - b / √2
  let n := 2 * a * (a + 1) + b ^ 2
  have lo : 2 * a ≤ m := Nat.le_floor (by push_cast; unfold L; linarith [(abs_lt.mp h).2])
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have pos : 0 ≤ L := by unfold L; positivity
  refine ⟨pos, ?_⟩
  intro many
  have one : (m : ℝ) ^ 2 + 1 ≤ n := by exact_mod_cast (show m ^ 2 + 1 ≤ n from many)
  have hx : 0 ≤ x := sub_nonneg.mpr (Nat.floor_le pos)
  have hx' : x < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)
  have ht : t ≤ 1 - x := by
    have : 2 * (a : ℝ) ≤ m := by exact_mod_cast lo
    unfold t x L
    linarith
  have ht' : -1 < t := (abs_lt.mp h).1
  have cost : L ^ 2 - n = L - t * (t + 1) := staircase_waste a b
  have excess : (n : ℝ) - (m : ℝ) ^ 2 ≤ (2 * x - 1) * m + 2 * (1 - x) ^ 2 := by
    have prod := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 2 - x + t by linarith)
    unfold x at prod ⊢
    linarith only [prod, cost]
  have high : 1 / 2 < x := by
    by_contra! small
    nlinarith only [one, excess, mul_nonneg hx (show 0 ≤ 1 / 2 - x by linarith),
      mul_nonneg (show 0 ≤ 1 - 2 * x by linarith) (sub_nonneg.mpr hm), small]
  have err : 2 * (1 - x) ^ 2 < 1 / 2 := by
    linarith [mul_pos (sub_pos.mpr high) (show 0 < 3 / 2 - x by linarith)]
  exact ⟨high, excess.trans_lt (add_lt_add_right err _)⟩

private theorem root_bounds : 5 / 4 < √2 ∧ √2 < 2 := by
  constructor <;> nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]

private theorem strip_count {k : ℕ} (hk : 2 ≤ k) :
    (stripCount k : ℝ) = (k : ℝ) ^ 2 - k + 3 + stripFloor k ∧
    (stripFloor k : ℝ) ≤ ((k : ℝ) - 2) * √2 := by
  have h : k ≤ k ^ 2 := by simpa [sq] using Nat.le_mul_self k
  have k2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact ⟨by simp [stripCount, Nat.cast_sub h], Nat.floor_le (mul_nonneg
    (sub_nonneg.mpr k2) (sqrt_nonneg _))⟩

/-- A common comparison for both strips. The nominal integer part k
can be smaller than the actual one only if the grid already wins. -/
private theorem strip_bound {k n : ℕ} {L : ℝ} (hk : 2 ≤ k)
    (lo : √2 / 2 ≤ L - k) (cap : (n : ℝ) ≤ ((k : ℝ) + 1) ^ 2)
    (count : (n : ℝ) ≤ (k : ℝ) ^ 2 - k + 2 + (L - 2) * √2) : ExcessBound L n := by
  have k2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have pos : 0 ≤ L := by linarith [root_bounds.1]
  refine ⟨pos, ?_⟩
  intro many
  have floor : ⌊L⌋₊ = k := by
    apply (Nat.floor_eq_iff pos).mpr
    refine ⟨by linarith [root_bounds.1], ?_⟩
    by_contra! cross
    have sub : k + 1 ≤ ⌊L⌋₊ := Nat.le_floor (by simpa using cross)
    have upper : n ≤ (k + 1) ^ 2 := by exact_mod_cast cap
    exact many.not_ge (upper.trans (Nat.pow_le_pow_left sub 2))
  rw [floor]
  refine ⟨by linarith [root_bounds.1], ?_⟩
  have prod := mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ 2 * k - √2 by linarith [root_bounds.2])
  linarith only [prod, count, root_bounds.1, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem strip_cap {k : ℕ} (hk : 2 ≤ k) :
    (stripCount k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by
  obtain ⟨eq, le⟩ := strip_count hk
  have k2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith [mul_le_mul_of_nonneg_left root_bounds.2.le (sub_nonneg.mpr k2)]

theorem Family.excess {L : ℝ} {n : ℕ} (h : Family L n) : ExcessBound L n := by
  induction h with
  | staircase a b ha h => exact staircase_bound ha h
  | standard k hk =>
    obtain ⟨eq, le⟩ := strip_count hk
    apply strip_bound hk (by linarith) (by linarith [strip_cap hk])
    linarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  | longer k hk =>
    have ht := Nat.lt_floor_add_one (((k : ℝ) - 2) * √2)
    have root : 0 < √2 := by positivity
    have eq := div_mul_cancel₀ ((stripFloor k : ℝ) + 2) root.ne'
    apply strip_bound hk
    · apply le_of_mul_le_mul_right _ root
      unfold stripFloor at *
      linarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · push_cast
      exact strip_cap hk
    · push_cast
      linarith [(strip_count hk).1]
  | @layer L n _ ih =>
    obtain ⟨pos, bound⟩ := ih
    unfold ExcessBound
    rw [Nat.floor_add_one pos]
    refine ⟨by linarith, ?_⟩
    intro many
    obtain ⟨lo, hi⟩ := bound (by nlinarith)
    push_cast
    constructor <;> linarith

theorem Family.waste {L : ℝ} {n : ℕ} (h : Family L n) (many : ⌊L⌋₊ ^ 2 < n) :
    L - 3 / 4 < L ^ 2 - n := by
  obtain ⟨_, hi⟩ := h.excess.2 many
  linarith only [hi, sq_nonneg (L - ⌊L⌋₊ - 1 / 2)]

theorem staircase_pos {a b : ℕ} (ha : 1 ≤ a) (close : |(a : ℝ) - b / √2| < 1) :
    1 ≤ b := by
  by_contra! zero
  have : b = 0 := by omega
  have large : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  exact large.not_gt (by simpa [this] using (abs_lt.mp close).2)

/-- The upright grid is strictly smaller whenever it holds all the tiles. -/
theorem Family.irrational {L : ℝ} {n : ℕ} (h : Family L n) : Irrational L := by
  induction h with
  | staircase a b ha close =>
    have hb : b ≠ 0 := Nat.ne_of_gt (staircase_pos ha close)
    simpa using (irrational_sqrt_two.natCast_div hb).natCast_add (a + 1)
  | standard k _ =>
    simpa using (irrational_sqrt_two.div_natCast (by decide : (2 : ℕ) ≠ 0)).natCast_add k
  | longer k _ =>
    have nz : stripFloor k + 2 ≠ 0 := by omega
    simpa using (irrational_sqrt_two.natCast_div nz).natCast_add 2
  | layer _ ih => simpa using ih.add_natCast 1

theorem standard_floor (m : ℕ) : ⌊(m : ℝ) + √2 / 2⌋₊ = m :=
  (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith [root_bounds.1], by linarith [root_bounds.2]⟩

/-- Extending a standard strip from integer part k to m adds exactly m²-k² tiles. -/
theorem standard_layers {k m : ℕ} (hk : 2 ≤ k) (km : k ≤ m) :
    Family (m + √2 / 2) (stripCount k + (m ^ 2 - k ^ 2)) := by
  induction m, km using Nat.le_induction with
  | base => simpa using Family.standard k hk
  | succ m km ih =>
    have layers := ih.layer
    rw [standard_floor] at layers
    have add : (m + 1) ^ 2 - k ^ 2 = m ^ 2 - k ^ 2 + 2 * m + 1 := by
      have step : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
      have := Nat.pow_le_pow_left km 2
      omega
    rw [Nat.cast_succ, add, ← add_assoc, ← add_assoc, add_right_comm (m : ℝ)]
    exact layers

/-- The excess over the grid is nondecreasing. A fresh strip at m
therefore dominates every earlier standard strip extended to m. -/
theorem stripCount_extension {k m : ℕ} (hk : 2 ≤ k) (km : k ≤ m) :
    stripCount k + (m ^ 2 - k ^ 2) ≤ stripCount m := by
  have step : stripFloor k + (m - k) ≤ stripFloor m := by
    apply Nat.le_floor
    rw [Nat.cast_add, Nat.cast_sub km]
    have le : (k : ℝ) ≤ m := by exact_mod_cast km
    linarith only [(strip_count hk).2, mul_nonneg (sub_nonneg.mpr le)
      (show 0 ≤ √2 - 1 by linarith [root_bounds.1])]
  have sq : k ≤ k ^ 2 := by simpa [sq] using Nat.le_mul_self k
  have := Nat.pow_le_pow_left km 2
  unfold stripCount
  omega

/-- Counts at the last integer parts before the three standard-strip cutoffs. -/
theorem stripCount_thresholds :
    stripCount 24 = 586 ∧ stripCount 32 = 1037 ∧ stripCount 36 = 1311 := by
  have bounds : 1414 / 1000 < √2 ∧ √2 < 1415 / 1000 := by
    constructor <;> nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]
  obtain ⟨a, b, c⟩ : stripFloor 24 = 31 ∧ stripFloor 32 = 42 ∧ stripFloor 36 = 48 := by
    refine ⟨?_, ?_, ?_⟩ <;> apply (Nat.floor_eq_iff (by norm_num)).mpr <;>
      constructor <;> norm_num <;> linarith [bounds.1, bounds.2]
  norm_num [stripCount, a, b, c]

/-- It suffices to beat this real bound to reach the integral target. -/
theorem stripCount_sub_one {m : ℕ} (hm : 2 ≤ m) :
    (stripCount m : ℝ) - 1 ≤ (m : ℝ) ^ 2 + ((√2 - 1) * m + 2 - 2 * √2) := by
  obtain ⟨eq, le⟩ := strip_count hm
  linarith

end SquarePacking.Goebel
