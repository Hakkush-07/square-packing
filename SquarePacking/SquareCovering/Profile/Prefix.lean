module

public import SquarePacking.SquareCovering.Profile.Affine
public import SquarePacking.SquareCovering.Profile.Narrow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Covering a cut with one bend over an integer base -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Profile

open Construction

variable {a : Timing} {d T q ω A : ℝ}

theorem room {u : ℝ} (scale : a.t * d ^ 2 = 1) (h : 1 ≤ a.t ^ 2 * u) : 4 * d ^ 2 ≤ u := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos a.pos)
  linarith only [congrArg (a.t * ·) scale, a.small, h]

/-- Permit the two bases on either side of the bend to have length zero. -/
private theorem part (hd : 1000000 ≤ d) (scale : a.t * d ^ 2 = 1) {b : ℕ}
    (lo : a.t ≤ q) (hi : q ≤ 3 * a.t)
    (wide : 1 ≤ a.t ^ 2 * (T - q * b)) :
    Build univ (b * T - q * (b : ℝ) ^ 2 / 2 + 8000 * (d ^ 2 + a.t * d * b))
      (fun x y => 0 < b ∧ retired b T q x y) := by
  by_cases h : 0 < b
  · exact (separated hd scale h lo hi (room scale wide)).mono
      (by linarith only [sq_nonneg d]) (fun _ _ p => p.2)
  have z := Nat.eq_zero_of_not_pos h
  refine ⟨0, Fin.elim0, ?_, fun i => i.elim0, fun _ _ p => (h p.1).elim⟩
  simp only [z, Nat.cast_zero, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0),
    zero_div, sub_zero, add_zero, zero_add]
  positivity

/-- Round the bend down once. The same rounded line is used to start
the strip against the wall. -/
theorem bent (hd : 1000000 ≤ d) (scale : a.t * d ^ 2 = 1) {U : ℕ} (hu : 0 < U)
    (lo : a.t ≤ q) (inc : 0 ≤ ω) (hi : q + ω ≤ 3 * a.t) (ha : 0 ≤ A)
    (wide : 1 ≤ a.t ^ 2 * (T - (q + ω) * U)) :
    ∃ b : ℕ, (b : ℝ) ≤ U ∧ (b : ℝ) ≤ A ∧ min (U : ℝ) A ≤ b + 1 ∧
    Build univ (U * T - wedge U q ω b + 16000 * (d ^ 2 + a.t * d * U))
      (fun x y => 0 ≤ x ∧ x ≤ U ∧ q * x + ω * min x A ≤ y ∧ y ≤ T) := by
  let b := ⌊min (U : ℝ) A⌋₊
  have l : (b : ℝ) ≤ min (U : ℝ) A := Nat.floor_le (le_min (Nat.cast_nonneg _) ha)
  have bl := l.trans (min_le_left ..)
  have ba := l.trans (min_le_right ..)
  have bu : b ≤ U := Nat.cast_le.mp bl
  have qp := a.pos.trans_le lo
  have x := part hd scale (b := b) (T := T) (by linarith only [inc,lo] : a.t ≤ q + ω)
    hi (wide.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
      (mul_le_mul_of_nonneg_left bl (by positivity)) _) (sq_nonneg _)))
  have z := part hd scale (b := U - b) (T := T - (q + ω) * b) lo
    (by linarith only [hi,inc]) (by
      rw [Nat.cast_sub bu]
      apply wide.trans
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      linarith only [mul_le_mul_of_nonneg_left bl inc])
  refine ⟨b, bl, ba, (Nat.lt_floor_add_one _).le,
    (x.union (z.move b ((q + ω) * b))).mono ?_ ?_⟩
  · unfold wedge
    rw [Nat.cast_sub bu]
    have ht := a.pos
    have dp : 0 < d := by linarith only [hd]
    linarith only [show 0 ≤ a.t * d * U by positivity]
  rintro u v ⟨u0,u1,v0,v1⟩
  by_cases before : u ≤ b ∧ 0 < b
  · rw [min_eq_left (before.1.trans ba)] at v0
    exact Or.inl ⟨before.2,u0,before.1,by linarith only [v0],v1⟩
  have after : (b : ℝ) ≤ u := le_of_not_gt fun h =>
    before ⟨h.le, by exact_mod_cast u0.trans_lt h⟩
  have lt : b < U := bu.lt_of_ne (fun e => before ⟨by rw [e]; exact u1, e.symm ▸ hu⟩)
  have r := mul_le_mul_of_nonneg_left (le_min after ba) inc
  right
  refine ⟨Nat.sub_pos_of_lt lt, sub_nonneg.mpr after, ?_, ?_, ?_⟩
  · rw [Nat.cast_sub bu]; linarith only [u1]
  · linarith only [r,v0]
  · linarith only [v1]

theorem split_width (hd : 1000000 ≤ d) (scale : a.t * d ^ 2 = 1) {N : ℕ}
    (low : 1 / 4 ≤ a.t ^ 2 * N) :
    ∃ U : ℕ, 0 < U ∧ 1000 * d ^ 2 ≤ N - (U : ℝ) ∧ N - (U : ℝ) ≤ 1001 * d ^ 2 := by
  have big : 1002 * d ^ 2 ≤ N := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos a.pos)
    linarith only [low, congrArg (a.t * ·) scale, a.small]
  have one : 1 ≤ d ^ 2 := one_le_pow₀ (by linarith)
  let U := ⌊(N : ℝ) - 1000 * d ^ 2⌋₊
  have l : (U : ℝ) ≤ N - 1000 * d ^ 2 := Nat.floor_le (by linarith only [one,big])
  have r : N - 1000 * d ^ 2 < U + 1 := Nat.lt_floor_add_one _
  exact ⟨U,by exact_mod_cast (show (0 : ℝ) < U by linarith only [r,big,one]),
    by linarith only [l],by linarith only [r,one]⟩

theorem span {U : ℝ} (scale : a.t * d ^ 2 = 1) (hi : a.t ^ 2 * U ≤ 12) :
    a.t * U ≤ 12 * d ^ 2 := by
  apply le_of_mul_le_mul_left _ a.pos
  linarith only [scale, hi]

/-- A coarser length bound than the exact polynomial for a truncated
wedge suffices at the wall. -/
theorem tip_error {U N b W : ℝ} (an : A ≤ N) (scale : a.t * d ^ 2 = 1)
    (lo : a.t ≤ q) (inc : 0 ≤ ω) (hi : q + ω ≤ 3 * a.t)
    (un : 0 ≤ U) (nu : U ≤ N) (upper : a.t ^ 2 * N ≤ 12) (near : N - 4 ≤ W)
    (len : N - U ≤ 1001 * d ^ 2) (bb : 0 ≤ b) (bu : b ≤ U) (ba : b ≤ A)
    (r : min U A ≤ b + 1) :
    wedge N q ω A - wedge U q ω b ≤
      (W - U) * (q * U + ω * b) + 4000000 * d ^ 2 := by
  have ht := a.pos
  have qp := ht.trans_le lo
  have small : q * U + ω * b ≤ 36 * d ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_right hi un, mul_le_mul_of_nonneg_left bu inc,
      mul_le_mul_of_nonneg_left nu ht.le, span scale upper]
  have sq : (A - b) * (N - b) - (A - b) ^ 2 / 2 ≤ (N - U) ^ 2 / 2 + N := by
    rcases min_le_iff.mp r with l | l
    · have h : (A - b) * (N - b) - (A - b) ^ 2 / 2 =
          (A - b) * (N - U) - (A - b) ^ 2 / 2 + (A - b) * (U - b) := by ring
      linarith only [h, sq_nonneg (N - U - (A - b)),
        mul_le_mul_of_nonneg_left l (sub_nonneg.mpr ba),an,bb]
    · linarith only [mul_le_mul_of_nonneg_right l (sub_nonneg.mpr (bu.trans nu)),
        sq_nonneg (N - U),sq_nonneg (A - b),bb]
  have s := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr nu) len 2) ht.le
  have area := congrArg (· * d ^ 2) scale
  have j := mul_le_mul_of_nonneg_right near (show 0 ≤ q * U + ω * b by positivity)
  unfold wedge
  linarith only [j,s,area,small,mul_le_mul_of_nonneg_left sq inc,
    mul_le_mul_of_nonneg_right hi (sq_nonneg (N-U)),mul_le_mul_of_nonneg_right hi (un.trans nu),
    mul_nonneg qp.le (un.trans nu),span scale upper,sq_nonneg d]

end SquarePacking.SquareCovering.Profile
