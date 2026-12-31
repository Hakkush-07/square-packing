module

public import SquarePacking.SquareCovering.Sharp.Run
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing the first cut by varying its height -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Sharp

open Construction Profile

variable {a : Timing} {u w H : ℝ}

theorem initial_width (h : Scale a u) {N : ℕ} (le : N * gain a.t ≤ 1) :
    a.z * N ≤ 1 + 4 * a.t ^ 2 := by
  have ht := a.pos
  have one := stretch_one a.t
  have up := (a.gains le_rfl (show a.t ≤ 2 * a.t by linarith only [ht])).2.2
  have eq : a.t ^ 2 = stretch a.t * (stretch a.t + 1) * gain a.t := by
    linarith only [congrArg (· * (stretch a.t + 1)) (stretch_gain a.t), stretch_sq a.t]
  linarith only [congrArg (· * (N : ℝ)) h.wall, congrArg (· * (N : ℝ)) eq,
    mul_le_mul_of_nonneg_left le (show 0 ≤ stretch a.t * (stretch a.t + 1) from
      mul_nonneg (stretch_pos _).le (by linarith only [one])),
    stretch_sq a.t, up, sq_nonneg a.t]

/-- Choose the floor of the reciprocal gain, then slide the starting
height by less than `1/z` to realize the desired width exactly. -/
theorem anchor (h : Scale a u) (wide : 20 ≤ a.t ^ 2 * w)
    (tall : 100 ≤ a.t ^ 2 * H) (bound : a.t ^ 3 * H ≤ u⁻¹) :
    ∃ (s : State a) (j : ℕ) (S : ℝ), Ready s u ∧ 0 < j ∧ (j : ℝ) ≤ w ∧
      10 ≤ a.t ^ 2 * S ∧ a.t ^ 2 * S ≤ 12 ∧
      width s = w + a.z * S - j ∧ s.T = H - S ∧ s.q = a.t := by
  have ht := a.pos
  have hz := a.zp
  have hu := h.up
  have ps := sq_pos_of_pos ht
  have qh : a.t ≤ 2 * a.t := by linarith only [ht]
  have gp := a.gain_pos le_rfl qh
  let N := ⌊1 / gain a.t⌋₊
  have le : N * gain a.t ≤ 1 := (le_div_iff₀ gp).mp (Nat.floor_le (by positivity))
  have low : 1 - gain a.t < N * gain a.t := by
    linarith only [show 1 < (N + 1 : ℝ) * gain a.t from
      (div_lt_iff₀ gp).mp (Nat.lt_floor_add_one _)]
  have high : N * gain a.t ≤ 3 := by linarith only [le]
  have sz := a.sizes le_rfl qh low.le high
  let W := N - N * gain a.t - (2 + 500 * u⁻¹) * a.t
  have bill := mul_le_mul_of_nonneg_right h.small ht.le
  have ep := mul_pos (inv_pos.mpr hu) ht
  have big : 10 ≤ W := by unfold W; linarith only [sz.2.2, le, bill, a.small]
  have fit : W < w := by
    have nw : (N : ℝ) < w := by
      apply lt_of_mul_lt_mul_left _ ps.le
      linarith only [sz.2.1, wide]
    unfold W
    linarith only [nw, mul_nonneg (Nat.cast_nonneg N) gp.le, ht, ep]
  let j := ⌈w + 5 - W⌉₊
  have jl : w + 5 - W ≤ j := Nat.le_ceil _
  have ju : (j : ℝ) < w + 5 - W + 1 := Nat.ceil_lt_add_one (by linarith only [fit])
  let S := (W - w + j) / a.z
  have eq : a.z * S = W - w + j := mul_div_cancel₀ _ hz.ne'
  have se : 10 ≤ a.t ^ 2 * S := by linarith only [jl, eq, congrArg (· * S) h.wall]
  have su : a.t ^ 2 * S ≤ 12 := by linarith only [ju, eq, congrArg (· * S) h.wall]
  have sp : 0 < S := pos_of_mul_pos_right (by linarith only [se] : 0 < a.t ^ 2 * S) ps.le
  let T := H - S
  have top : 29 ≤ a.t ^ 2 * T := by unfold T; linarith only [tall,su]
  have tp : 0 < T := pos_of_mul_pos_right (by linarith only [top] : 0 < a.t ^ 2 * T) ps.le
  have tiny : a.t ^ 3 * T ≤ u⁻¹ := by
    unfold T
    linarith only [bound, mul_pos (pow_pos ht 3) sp]
  have rate : a.t + 20 * a.t ^ 4 * T ≤ slope a u := by
    unfold slope
    linarith only [mul_le_mul_of_nonneg_left tiny ht.le]
  have ceil : slope a u ≤ 2 * a.t := by unfold slope; linarith only [bill,ht]
  have reserve : a.t ^ 2 * a.z * T ≤ u⁻¹ * a.t := by
    linarith only [mul_le_mul_of_nonneg_left tiny ht.le,
      mul_le_mul_of_nonneg_right a.upper (mul_nonneg ps.le tp.le)]
  have price := initial_width h le
  have cost : a.t * a.z * (T * a.z) ≤ a.t := by
    have aux := mul_le_mul_of_nonneg_right a.upper (mul_pos hz tp).le
    linarith only [mul_le_mul_of_nonneg_left aux ht.le, mul_le_mul_of_nonneg_left reserve ht.le,
      mul_le_mul_of_nonneg_left bill ht.le, a.tiny, ht]
  have pn : a.z * N ≤ 2 := by linarith only [price, a.tiny, a.small]
  have left : 500 * a.t + 3 * a.t * a.z * (N + 4 * T * a.z) ≤
      N - N * gain a.t - (W - 600 * a.t) := by
    unfold W
    linarith only [cost, mul_le_mul_of_nonneg_left pn ht.le, ht, ep]
  have right : N - N * gain a.t - (W - 600 * a.t) + 100 * a.t ^ 2 * a.z * T ≤
      1500 * a.t := by
    unfold W
    linarith only [reserve,bill,ht]
  let s : State a := ⟨W - 600 * a.t, T, a.t, N, top, le_rfl, rate.trans ceil, low,
    high, left, right⟩
  have ws : width s = W := sub_add_cancel _ _
  have es : slack s = (2 + 500 * u⁻¹) * a.t := by
    unfold slack
    rw [ws]
    change (N : ℝ) - N * gain a.t - W = _
    unfold W
    ring
  refine ⟨s,j,S,⟨rate,le,?_,?_⟩,by exact_mod_cast (show (0 : ℝ) < j by
    linarith only [jl,fit]),by linarith only [ju,big],se,su,by linarith only [ws,eq],rfl,rfl⟩
  · rw [es]
    have fee : slope a u * (a.z * N) ≤ (1 + 50 * u⁻¹) * a.t := by
      unfold slope
      linarith only [mul_le_mul_of_nonneg_left price ht.le, mul_le_mul_of_nonneg_left pn ep.le,
        mul_le_mul_of_nonneg_left a.tiny ht.le, mul_le_mul_of_nonneg_right h.low ht.le, ep]
    change (1 + 100 * u⁻¹) * a.t + slope a u * a.z * N + 100 * a.t ^ 2 * a.z * T ≤ _
    linarith only [fee,reserve,ep]
  · rw [es]
    change _ + 100 * a.t ^ 2 * a.z * T ≤ _
    linarith only [reserve,ep]

end SquarePacking.SquareCovering.Sharp
