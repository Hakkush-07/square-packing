module

public import SquarePacking.SquareCovering.Construction.Stacks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Covering a block between two sloping cuts

Index both kinds of tile by the same rectangle of pairs. In row `i`,
the first `⌊r i⌋` indices pay for upright columns. For each such column
the indices form a suffix. Starting these columns at a common affine
offset avoids a second rounding error, including in a shortened block.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Profile

open Construction

structure Block where
  M : ℕ
  N : ℕ
  W : ℝ
  z : ℝ
  q : ℝ
  g : ℝ
  r : ℝ
  ω : ℝ
  hm : 0 < M
  hn : 0 < N
  hz : 0 ≤ z
  hq : 0 ≤ q
  hg : 1 ≤ g
  hr : 0 < r
  hw : 0 ≤ ω
  sq : g ^ 2 = 1 + q ^ 2
  drift : (g - 1) * r = z * g ^ 2
  rise : ω * r = g - 1
  length : r * M ≤ N
  slack : g * (W + z * g + q + z * q * N) + (g - 1) ≤ N
  shallow : z * q < 1

namespace Block

variable (s : Block)

/-- An affine upper cut, capped where the tilted rows run out. -/
def region : Region := fun x y =>
  0 ≤ x ∧ x ≤ s.W + s.z * y ∧ s.q * x ≤ y ∧
    y - s.q * x ≤ s.M * s.g ∧ y - s.q * x ≤ s.M - s.q + s.ω * x

def step (i : ℕ) := ⌊s.r * i⌋₊

theorem gp : 0 < s.g := zero_lt_one.trans_le s.hg

theorem step_lt {i : ℕ} (hi : i < s.M) : s.step i < s.N := by
  apply (Nat.cast_lt (α := ℝ)).mp
  exact (Nat.floor_le (mul_nonneg s.hr.le (Nat.cast_nonneg i))).trans_lt
    ((mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hi) s.hr).trans_le s.length)

private theorem right {x y : ℝ} (h : s.region x y) {i : ℕ} (hi : i < s.M)
    (top : y - s.q * x ≤ (i + 1 : ℝ) * s.g) :
    s.g * x + s.q ≤ s.N + (s.g - 1) * s.step i := by
  have d := congrArg (· * (i : ℝ)) s.drift
  have limit : (s.step i : ℝ) ≤ s.N := Nat.cast_le.mpr (s.step_lt hi).le
  have gap := mul_le_mul_of_nonneg_left
    (show s.r * i ≤ s.step i + 1 by exact (Nat.lt_floor_add_one _).le)
    (sub_nonneg.mpr s.hg)
  have aux : s.g * (s.W + s.z * ((i + 1 : ℝ) * s.g + s.q * s.N) + s.q) ≤
      s.N + (s.g - 1) * s.step i := by
    linarith only [gap, d, s.slack]
  have endx : x ≤ s.N := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr s.shallow)
    have a : s.W + s.z * ((i + 1 : ℝ) * s.g + s.q * s.N) + s.q ≤ s.N := by
      apply le_of_mul_le_mul_left _ s.gp
      linarith only [aux, mul_le_mul_of_nonneg_left limit (sub_nonneg.mpr s.hg)]
    linarith only [a, h.2.1, mul_le_mul_of_nonneg_left top s.hz, s.hq]
  have wall : x ≤ s.W + s.z * ((i + 1 : ℝ) * s.g + s.q * s.N) := by
    apply h.2.1.trans
    have le := mul_le_mul_of_nonneg_left endx s.hq
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [top, le]) s.hz)
  linarith only [aux, mul_le_mul_of_nonneg_left wall s.gp.le,
    mul_le_mul_of_nonneg_right s.hg s.hq]

def offset (j : ℕ) := s.q * j + s.ω * (j + 1)
def start (i : ℕ) := s.g * s.step i + s.q * i

def cell (i j : ℕ) : Region :=
  if j < s.step i then fun x y =>
    (j : ℝ) ≤ x ∧ x ≤ j + 1 ∧ s.offset j + i ≤ y ∧ y ≤ s.offset j + i + 1
  else block s.q s.g (s.start i + (j - s.step i : ℝ)) i 1 1

theorem cell_build (i j : ℕ) : Build univ 1 (s.cell i j) := by
  unfold cell
  split
  · have a := (Build.upright (A := univ) (mem_univ _) (by decide : 0 < 1)
      (by decide : 0 < 1)).move j (s.offset j + i)
    refine a.mono (by norm_num) ?_
    rintro x y ⟨h₁, h₂, h₃, h₄⟩
    simp only [box, mem_Icc, Nat.cast_one]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · simpa using Build.rotated (A := univ) (mem_univ _) s.gp s.sq
      (s.start i + (j - s.step i : ℝ)) i (by decide : 0 < 1) (by decide : 0 < 1)

private theorem tilted {x y : ℝ} (h : s.region x y) {i : ℕ} (hi : i < s.M)
    (lo : (i : ℝ) ≤ (y - s.q * x) / s.g) (up : (y - s.q * x) / s.g ≤ i + 1)
    (hx : (s.step i : ℝ) ≤ x) : ∃ j < s.N, s.cell i j x y := by
  let u := (x + s.q * y) / s.g
  have e : u = s.g * x + s.q * ((y - s.q * x) / s.g) := by
    unfold u
    have hg := s.gp
    field_simp
    linear_combination -x * s.sq
  have low : s.start i ≤ u := by
    unfold start
    linarith only [e, mul_le_mul_of_nonneg_left hx s.gp.le, mul_le_mul_of_nonneg_left lo s.hq]
  have high : u ≤ s.start i + (s.N - s.step i : ℝ) := by
    unfold start
    linarith only [e, s.right h hi ((div_le_iff₀ s.gp).mp up),
      mul_le_mul_of_nonneg_left up s.hq]
  have lt := s.step_lt hi
  obtain ⟨j, a, b⟩ := grid_interval (Nat.sub_pos_of_lt lt) (x := u - s.start i)
    ⟨sub_nonneg.mpr low, by rw [Nat.cast_sub lt.le]; linarith only [high]⟩
  refine ⟨s.step i + j.val, by omega, ?_⟩
  rw [cell, ite_eq_right (by omega), Nat.cast_add]
  exact ⟨⟨by change _ ≤ u; linarith only [a], by change u ≤ _; linarith only [b]⟩, lo, up⟩

private theorem upright {x y : ℝ} (h : s.region x y) {i : ℕ} (hi : i < s.M)
    (lo : (i : ℝ) ≤ (y - s.q * x) / s.g) (hx : x < s.step i) :
    ∃ k < s.M, ∃ j < s.N, s.cell k j x y := by
  obtain ⟨j, left, right⟩ := grid_interval
    (show 0 < s.step i by exact_mod_cast lt_of_le_of_lt h.1 hx) (x := x) ⟨h.1, hx.le⟩
  let m := ⌈(j.val + 1 : ℝ) / s.r⌉₊
  have mi : m ≤ i := Nat.ceil_le.mpr ((div_le_iff₀ s.hr).mpr (by
    have a : (j.val : ℝ) + 1 ≤ s.step i := by exact_mod_cast j.isLt
    linarith only [a, show (s.step i : ℝ) ≤ s.r * i from Nat.floor_le
      (mul_nonneg s.hr.le (Nat.cast_nonneg i))]))
  have jm : (j.val + 1 : ℝ) ≤ m * s.r := (div_le_iff₀ s.hr).mp (Nat.le_ceil _)
  have low : s.offset j.val + m ≤ y := by
    have a := mul_le_mul_of_nonneg_left jm s.hw
    have b := congrArg (· * (m : ℝ)) s.rise
    unfold offset
    linarith only [a, b, (le_div_iff₀ s.gp).mp lo, mul_le_mul_of_nonneg_left left s.hq,
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr mi) s.gp.le]
  have high : y ≤ s.offset j.val + s.M := by
    unfold offset
    linarith only [h.2.2.2.2, mul_le_mul_of_nonneg_left right (add_nonneg s.hq s.hw)]
  have lt := mi.trans_lt hi
  obtain ⟨k, a, b⟩ := grid_interval (Nat.sub_pos_of_lt lt) (x := y - (s.offset j.val + m))
    ⟨sub_nonneg.mpr low, by rw [Nat.cast_sub lt.le]; linarith only [high]⟩
  have ord : j.val < s.step (m + k.val) := by
    apply Nat.le_floor
    push_cast
    linarith only [jm, mul_nonneg s.hr.le (Nat.cast_nonneg k.val)]
  refine ⟨m + k.val, by omega, j.val, j.isLt.trans (s.step_lt hi), ?_⟩
  rw [cell, ite_eq_left ord, Nat.cast_add]
  exact ⟨left, right, by linarith only [a], by linarith only [b]⟩

/-- The indices paid for by the tilted rows and the upright columns
partition a single rectangle, even when the top cut is shortened. -/
theorem build : Build univ (s.M * (s.N : ℝ)) s.region := by
  have row (i : ℕ) : Build univ (s.N + 0 * (i : ℝ))
      (fun x y => ∃ j < s.N, s.cell i j x y) := by
    simpa using Build.layers s.N 1 0 (s.cell i) (fun j _ => by simpa using s.cell_build i j)
  refine (Build.layers s.M s.N 0 _ (fun i _ => row i)).mono (by simp) ?_
  intro x y h
  obtain ⟨i, lo, up⟩ := grid_interval s.hm (x := (y - s.q * x) / s.g)
    ⟨div_nonneg (sub_nonneg.mpr h.2.2.1) s.gp.le, (div_le_iff₀ s.gp).mpr h.2.2.2.1⟩
  rcases lt_or_ge x (s.step i) with left | right
  · exact s.upright h i.isLt lo left
  · exact ⟨i.val, i.isLt, s.tilted h i.isLt lo up right⟩

end Block
end SquarePacking.SquareCovering.Profile
