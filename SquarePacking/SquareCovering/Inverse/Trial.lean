module

public import SquarePacking.SquareCovering.Inverse.Scale
public import SquarePacking.SquareCovering.Sharp.Limits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Covering costs at sides just below the area bound -/

@[expose] public section
noncomputable section

open Filter Asymptotics Set
open scoped Topology

namespace SquarePacking.SquareCovering

namespace Inverse

variable {l : Filter ℕ} {L : ℕ → ℝ} {B : ℝ}

theorem trial_ratio (grow : Tendsto q l atTop)
    (row : ∀ᶠ n in l, (⌊q n⌋₊ : ℝ) < L n ∧ L n ≤ q n) :
    Tendsto (fun n => L n / q n) l (𝓝 1) := by
  have low := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop grow)
  rw [sub_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  · filter_upwards [grow.eventually (eventually_gt_atTop 0), row] with n hn h
    rw [le_div_iff₀ hn, sub_mul, one_mul, div_mul_cancel₀ _ hn.ne']
    linarith only [h.1, Nat.lt_floor_add_one (q n)]
  filter_upwards [grow.eventually (eventually_gt_atTop 0), row] with n hn h
  exact (div_le_one hn).mpr h.2

theorem trial_grows (grow : Tendsto q l atTop)
    (row : ∀ᶠ n in l, (⌊q n⌋₊ : ℝ) < L n ∧ L n ≤ q n) : Tendsto L l atTop := by
  apply tendsto_atTop_mono' _ _ (grow.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  filter_upwards [row] with n h
  linarith only [h.1, Nat.lt_floor_add_one (q n)]

theorem trial_gap_ratio (grow : Tendsto q l atTop)
    (apart : Tendsto (fun n => gap n * q n ^ (3 / 7 : ℝ)) l atTop)
    (row : ∀ᶠ n in l, (⌊q n⌋₊ : ℝ) < L n ∧ L n ≤ q n)
    (close : ∀ᶠ n in l, q n - L n ≤ B * scale n) :
    Tendsto (fun n => (⌈L n⌉₊ - L n) / gap n) l (𝓝 1) := by
  have hi := (tendsto_const_nhds (x := (1 : ℝ))).add ((scale_ratio grow apart).const_mul B)
  rw [mul_zero, add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_ ?_
  · filter_upwards [row] with n h
    rw [trial_gap h.1 h.2, le_div_iff₀ (gap_pos n), one_mul]
    exact le_add_of_nonneg_right (sub_nonneg.mpr h.2)
  filter_upwards [row, close] with n h le
  rw [trial_gap h.1 h.2, add_div, div_self (gap_pos n).ne', ← mul_div_assoc]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right le (gap_pos _).le)

/-- On the relative range, moving by at most a constant times the
predicted shift preserves the leading cost, as long as we stay above the grid. -/
theorem relative_price (grow : Tendsto q l atTop)
    (apart : Tendsto (fun n => gap n * q n ^ (3 / 7 : ℝ)) l atTop)
    (row : ∀ᶠ n in l, (⌊q n⌋₊ : ℝ) < L n ∧ L n ≤ q n)
    (close : ∀ᶠ n in l, q n - L n ≤ B * scale n) :
    Tendsto (fun n => excess ⊤ (L n) / (q n * scale n)) l (𝓝 Sharp.coefficient) := by
  have dist := trial_gap_ratio grow apart row close
  have ratio := trial_ratio grow row
  have transfer := dist.mul (ratio.rpow_const (p := (3 / 7 : ℝ)) (Or.inl one_ne_zero))
  rw [Real.one_rpow, mul_one] at transfer
  have far : Tendsto (fun n => (⌈L n⌉₊ - L n) * L n ^ (3 / 7 : ℝ)) l atTop := by
    apply (apart.atTop_mul_pos zero_lt_one transfer).congr'
    filter_upwards [row, grow.eventually (eventually_gt_atTop 0)] with n h hn
    have pl := (Nat.cast_nonneg _).trans_lt h.1
    have pd := gap_pos n
    rw [Real.div_rpow pl.le hn.le]
    field_simp
  have x := (sharp_relative (trial_grows grow row) far).mul
    ((ratio.rpow_const (p := (3 / 5 : ℝ)) (Or.inl one_ne_zero)).mul
      (dist.rpow_const (p := (2 / 5 : ℝ)) (Or.inl one_ne_zero)))
  rw [Real.one_rpow, Real.one_rpow, mul_one, mul_one] at x
  apply x.congr'
  filter_upwards [row, grow.eventually (eventually_gt_atTop 0)] with n h hn
  have pl := (Nat.cast_nonneg _).trans_lt h.1
  have pd := gap_pos n
  have pt : 0 < (⌈L n⌉₊ : ℝ) - L n := by
    rw [trial_gap h.1 h.2]
    exact add_pos_of_pos_of_nonneg pd (sub_nonneg.mpr h.2)
  rw [scale, ← mul_assoc (q n), area_unit hn,
    Real.div_rpow pl.le hn.le, Real.div_rpow pt.le pd.le]
  field_simp

end Inverse

end SquarePacking.SquareCovering
