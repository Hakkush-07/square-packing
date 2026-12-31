module

public import SquarePacking.SquareCovering.Construction.Parameters
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A uniform upper bound using three orientations

At scale `A` the choice `a = ⌊√(L / (8 A))⌋` bounds both the stack
and end costs whenever `A² ≥ L` and `A⁵ ≥ L³ Δ²`. A small value of `a`
or a small distance `Δ` to the next integer only needs the grid.
The coefficient `614400 = 3 · 8 · 160²` comes from using the grid when
`a < 160`. It is a coarse bound covering all `L ≥ 1`.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.SquareCovering

variable {L : ℝ}

/-- The ordinary grid tracks the distance to the next integer, including
the exact value zero at positive integer sides. -/
theorem excess_le_grid_gap {b : ℕ∞} (hb : 1 ≤ b) (hL : 1 ≤ L) :
    excess b L ≤ 3 * L * (⌈L⌉₊ - L) := by
  have pos := zero_lt_one.trans_le hL
  apply (excess_le_grid hb pos).trans
  have sum : (⌈L⌉₊ : ℝ) + L ≤ 3 * L := by linarith [Nat.ceil_lt_add_one pos.le]
  linarith only [mul_le_mul_of_nonneg_right sum (sub_nonneg.mpr (Nat.le_ceil L))]

namespace Construction

theorem bound {δ A : ℝ} (hL : 1 ≤ L) (deficit : δ = ⌈L⌉₊ - L) (hp : 0 < A)
    (h₁ : L ≤ A ^ 2) (h₂ : L ^ 3 * δ ^ 2 ≤ A ^ 5) :
    excess 3 L ≤ 614400 * A := by
  have grid : excess 3 L ≤ 3 * L * δ := by
    rw [deficit]
    exact excess_le_grid_gap (by norm_num) hL
  rcases le_or_gt (3 * L * δ) (192 * A) with near | gap
  · linarith only [grid, near, hp]
  have pos := zero_lt_one.trans_le hL
  let t := √(L / (8 * A))
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht' : t ^ 2 = L / (8 * A) := Real.sq_sqrt (by positivity)
  let a := ⌊t⌋₊
  have al : (a : ℝ) ≤ t := Nat.floor_le ht
  have au : t < (a : ℝ) + 1 := Nat.lt_floor_add_one t
  have pay (x : ℝ) (hx : t ≤ x) : L ≤ 8 * A * x ^ 2 := by
    have h := pow_le_pow_left₀ ht hx 2
    rw [ht'] at h
    linarith only [(div_le_iff₀ (by positivity : 0 < 8 * A)).mp h]
  rcases lt_or_ge a 160 with small | big
  · have lim : (a : ℝ) + 1 ≤ 160 := by exact_mod_cast (show a + 1 ≤ 160 by omega)
    have hd : δ ≤ 1 := by linarith only [deficit, Nat.ceil_lt_add_one pos.le]
    linarith only [grid, pay 160 (au.le.trans lim), mul_le_mul_of_nonneg_left hd pos.le]
  have ha : 160 ≤ (a : ℝ) := by exact_mod_cast big
  refine (balanced hp h₁ h₂ ha ?_ ?_ deficit gap).trans (by linarith only [hp])
  · have h := pow_le_pow_left₀ (Nat.cast_nonneg a) al 2
    rw [ht'] at h
    linarith only [(le_div_iff₀ (by positivity : 0 < 8 * A)).mp h]
  · linarith only [pay (2 * a) (by linarith only [au, ha])]

end Construction

/-- Including the grid alternative, the three-orientation cover has excess
of order at most `min (L Δ) (max (√L) (L^(3/5) Δ^(2/5)))`. -/
theorem three_orientation_upper (hL : 1 ≤ L) :
    let δ := (⌈L⌉₊ : ℝ) - L
    excess 3 L ≤ min (3 * L * δ)
      (614400 * max (√L) (L ^ (3 / 5 : ℝ) * δ ^ (2 / 5 : ℝ))) := by
  intro δ
  have hd : 0 ≤ δ := sub_nonneg.mpr (Nat.le_ceil L)
  have hl := zero_lt_one.trans_le hL
  refine le_min (excess_le_grid_gap (by norm_num) hL)
    (Construction.bound hL (δ := δ) rfl (lt_max_of_lt_left (Real.sqrt_pos.mpr hl)) ?_ ?_)
  · exact (Real.sq_sqrt hl.le).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2)
  · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (le_max_right _ _) 5)
    rw [mul_pow, ← Real.rpow_mul_natCast hl.le, ← Real.rpow_mul_natCast hd]
    norm_num

/-- The exponent is uniform in the fractional part and for every
orientation budget of at least three. -/
theorem excess_three_fifths_upper {b : ℕ∞} (hb : 3 ≤ b) (hL : 1 ≤ L) :
    excess b L ≤ 614400 * L ^ (3 / 5 : ℝ) := by
  have pos := zero_lt_one.trans_le hL
  have hd := sub_nonneg.mpr (Nat.le_ceil L)
  have hd' : (⌈L⌉₊ : ℝ) - L ≤ 1 := by linarith [Nat.ceil_lt_add_one pos.le]
  apply (excess_le_of_budget (by norm_num) hb L).trans
  apply ((three_orientation_upper hL).trans (min_le_right _ _)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine max_le ?_ ?_
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  · exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hd hd' (by norm_num))

open Asymptotics Filter

theorem excess_three_fifths_isBigO {b : ℕ∞} (hb : 3 ≤ b) :
    excess b =O[atTop] (fun L : ℝ => L ^ (3 / 5 : ℝ)) := by
  apply IsBigO.of_bound 614400
  filter_upwards [eventually_ge_atTop 1] with L hL
  have p : 0 ≤ L := zero_le_one.trans hL
  rw [Real.norm_of_nonneg (excess_nonneg (le_trans (by norm_num) hb) p),
    Real.norm_of_nonneg (by positivity)]
  exact excess_three_fifths_upper hb hL

end SquarePacking.SquareCovering
