module

public import SquarePacking.SquareCovering.Attainment
public import SquarePacking.SquareCovering.Sharp.Minimum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two scales for inverting the covering count -/

@[expose] public section
noncomputable section

open Filter Asymptotics Set
open scoped Topology

namespace SquarePacking.SquareCovering

namespace Inverse

def q (n : ℕ) : ℝ := √(n : ℝ)
def offset (n : ℕ) : ℝ := q n - ⌊q n⌋₊
/-- Distance to the next strictly larger integer, equal to one at a square count. -/
def gap (n : ℕ) : ℝ := 1 - offset n
def unitScale (n : ℕ) : ℝ := q n ^ (-(2 / 5) : ℝ)
def scale (n : ℕ) : ℝ := unitScale n * gap n ^ (2 / 5 : ℝ)

theorem q_nonneg (n : ℕ) : 0 ≤ q n := Real.sqrt_nonneg _
theorem q_sq (n : ℕ) : q n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)

theorem q_grows : Tendsto q atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem offset_nonneg (n : ℕ) : 0 ≤ offset n :=
  sub_nonneg.mpr (Nat.floor_le (q_nonneg _))

theorem gap_pos (n : ℕ) : 0 < gap n := by
  unfold gap offset
  linarith only [Nat.lt_floor_add_one (q n)]

theorem grid (n : ℕ) : (⌊q n⌋₊ : ℝ) ≤ side ⊤ n := by
  have h := (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg n)).mp
    (Nat.floor_le (q_nonneg n))
  exact (side_sq le_top _).symm.le.trans (side_mono _ (by exact_mod_cast h))

theorem within_row (n : ℕ) : q n - side ⊤ n ∈ Icc 0 (offset n) :=
  ⟨sub_nonneg.mpr (side_le_sqrt _ _), sub_le_sub_left (grid n) _⟩

theorem trial_gap {n : ℕ} {L : ℝ} (h : (⌊q n⌋₊ : ℝ) < L) (le : L ≤ q n) :
    (⌈L⌉₊ : ℝ) - L = gap n + (q n - L) := by
  have e : ⌈L⌉₊ = ⌊q n⌋₊ + 1 := by
    apply (Nat.ceil_eq_iff (Nat.succ_ne_zero _)).mpr
    rw [Nat.succ_sub_one, Nat.cast_succ]
    exact ⟨h, le.trans (Nat.lt_floor_add_one _).le⟩
  rw [e, Nat.cast_add, Nat.cast_one, gap, offset]
  ring

theorem unit_pos {n : ℕ} (hn : 0 < q n) : 0 < unitScale n :=
  Real.rpow_pos_of_pos hn _

theorem scale_pos {n : ℕ} (hn : 0 < q n) : 0 < scale n :=
  mul_pos (unit_pos hn) (Real.rpow_pos_of_pos (gap_pos _) _)

theorem scale_le (n : ℕ) : scale n ≤ unitScale n :=
  mul_le_of_le_one_right (Real.rpow_nonneg (q_nonneg _) _)
    (Real.rpow_le_one (gap_pos n).le (sub_le_self _ (offset_nonneg n)) (by norm_num))

theorem area_unit {n : ℕ} (hn : 0 < q n) :
    q n * unitScale n = q n ^ (3 / 5 : ℝ) := by
  rw [unitScale, mul_comm, ← Real.rpow_add_one hn.ne', show -(2 / 5 : ℝ) + 1 = 3 / 5 by norm_num]

theorem unit_zero : Tendsto unitScale atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp q_grows

variable {l : Filter ℕ}

/-- On the relative range the side correction is small even compared
with the distance to the next integer. -/
theorem scale_ratio (grow : Tendsto q l atTop)
    (apart : Tendsto (fun n => gap n * q n ^ (3 / 7 : ℝ)) l atTop) :
    Tendsto (fun n => scale n / gap n) l (𝓝 0) := by
  have small := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 7)).comp grow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small ?_ ?_
  · exact (grow.eventually (eventually_gt_atTop 0)).mono fun n hn =>
      (div_pos (scale_pos hn) (gap_pos n)).le
  filter_upwards [grow.eventually (eventually_gt_atTop 0),
    apart.eventually (eventually_ge_atTop 1)] with n hn far
  have h : q n ^ (-(3 / 7) : ℝ) ≤ gap n := by
    rw [Real.rpow_neg hn.le, ← one_div, div_le_iff₀ (by positivity)]
    exact far
  rw [scale, unitScale, mul_div_assoc, ← Real.rpow_sub_one (gap_pos n).ne']
  apply (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) h (by norm_num : (2 / 5 : ℝ) - 1 ≤ 0))
    (by positivity : 0 ≤ q n ^ (-(2 / 5) : ℝ))).trans
  rw [Function.comp_apply, ← Real.rpow_mul hn.le, ← Real.rpow_add hn]
  norm_num

end Inverse

/-- Predicted shortfall from the area side. The integer grid caps it
even for counts just above a square. -/
def sideCorrection (n : ℕ) : ℝ :=
  min (Inverse.offset n) (Sharp.coefficient / 2 * Inverse.scale n)

end SquarePacking.SquareCovering
