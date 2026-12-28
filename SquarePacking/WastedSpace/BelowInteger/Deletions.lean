module

public import SquarePacking.WastedSpace.BelowInteger.DeletionRow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Relative side correction below the next square count
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.BelowInteger

open Filter SharpWaste SharpWaste.Spans

open Asymptotics FourAngles Real
open scoped Topology

/-- Throughout the open row below j², the correction is relative as
soon as the number removed grows faster than j^(4/7). -/
theorem relative_deletions {m : ℕ → ℕ} (row : ∀ᶠ j in atTop, m j + 1 < 2 * j)
    (far : Tendsto (fun j => (m j : ℝ) / (j : ℝ) ^ (4 / 7 : ℝ)) atTop atTop) :
    (fun j => minimumSide (j ^ 2 - m j) - √((j ^ 2 - m j : ℕ) : ℝ)) ~[atTop]
      (fun j => 10 / 3 * (3 / 2 : ℝ) ^ (2 / 5 : ℝ) * (m j : ℝ) ^ (2 / 5 : ℝ) *
        (j : ℝ) ^ (-(4 / 5) : ℝ)) := by
  let K := fun j : ℕ => j - 1
  let n := fun j : ℕ => j ^ 2 - m j
  let a := fun j : ℕ => √(n j : ℝ) - (K j : ℝ)
  let g := fun j : ℕ => (1 - a j) * (2 * j) / m j
  let v := fun j : ℕ => (K j : ℝ) / j
  have grow : Tendsto K atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b + 1)] with j hj
    unfold K
    omega
  have live : ∀ᶠ j : ℕ in atTop, 0 < (j : ℝ) ∧ 0 < (K j : ℝ) ∧ 0 < (m j : ℝ) ∧
      a j ∈ Ioo (0 : ℝ) 1 ∧ 1 ≤ g j ∧ g j ≤ 1 / v j := by
    filter_upwards [row,eventually_ge_atTop 2,far.eventually (eventually_gt_atTop 0)]
      with j h hj hp
    have pm : 0 < m j := by
      by_contra! bad
      simp [Nat.eq_zero_of_le_zero bad] at hp
    have pk : 0 < K j := by unfold K; omega
    have pj : 0 < j := by omega
    exact ⟨by positivity,by positivity,by positivity,deletion_row hj pm h⟩
  have ratio : Tendsto v atTop (𝓝 1) := by
    have h := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1).const_sub 1
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with j hj
    have pj : 0 < (j : ℝ) := by exact_mod_cast hj
    unfold v K
    rw [Nat.cast_sub hj,Nat.cast_one,sub_div,div_self pj.ne']
  have limit : Tendsto g atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)) |>.div ratio one_ne_zero
    rw [div_one] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (live.mono fun j h => h.2.2.2.2.1) (live.mono fun j h => h.2.2.2.2.2)
  have gap : Tendsto (fun j => (1 - a j) * (K j : ℝ) ^ (3 / 7 : ℝ)) atTop atTop := by
    have h := (limit.div_const 2).mul (ratio.rpow_const
      (Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 7)))
    apply (far.atTop_mul_pos (by positivity) h).congr'
    filter_upwards [live] with j hj
    exact deletion_scale hj.1 hj.2.1 hj.2.2.1
  have area : ∀ᶠ j in atTop, √(n j : ℝ) = K j + a j :=
    Eventually.of_forall fun j => by unfold a; ring
  apply (relative_side grow (live.mono fun j h => h.2.2.2.1) area gap).trans
  have sharp := (limit.div ratio one_ne_zero).rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 2 / 5))
  rw [div_one,one_rpow] at sharp
  apply isEquivalent_of_tendsto_one
  apply sharp.congr'
  filter_upwards [live] with j hj
  exact (deletion_factor hj.1 hj.2.1 hj.2.2.1 hj.2.2.2.1.2).symm

end SquarePacking.WastedSpace.BelowInteger
