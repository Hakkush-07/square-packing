module

public import SquarePacking.WastedSpace.Transition.ExactGrid
public import SquarePacking.WastedSpace.FourAngles.FirstExtra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The exact leading constant for one extra square -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open Filter FourAngles Asymptotics
open scoped Topology

/-- The first extra tile already forces the full subcritical lower
bound, uniformly in how many additional tiles are requested. -/
theorem extra_lower {b : ℝ} (hb : b < sideCoefficient) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k ^ 2 < n →
      b < (k : ℝ) ^ (2 / 5 : ℝ) * (minimumSide n - k) := by
  filter_upwards [exact_grid hb] with k grid
  intro n hn
  have hr : 0 ≤ minimumSide n - k :=
    sub_nonneg.mpr (by simpa using minimumSide_mono hn.le)
  by_contra! small
  rw [mul_comm] at small
  have eq := (grid _ hr small).1
  rw [add_sub_cancel] at eq
  obtain ⟨hs,⟨P⟩⟩ := minimumSide_attained n
  have h := P.card_le_packingNumber hs hs
  rw [Fintype.card_fin, eq] at h
  exact hn.not_ge h

theorem first_limit :
    Tendsto (fun k : ℕ => (k : ℝ) ^ (2 / 5 : ℝ) * (minimumSide (k ^ 2 + 1) - k))
      atTop (𝓝 sideCoefficient) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [extra_lower hb] with k lower using lower _ (Nat.lt_succ_self _)
  intro b hb
  have small := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have gap : 0 < (b - sideCoefficient) / 610001 := div_pos (sub_pos.mpr hb) (by norm_num)
  filter_upwards [eventually_ge_atTop 1,small.eventually_lt_const gap] with k hk error
  apply (first_extra hk).trans_lt
  rw [← lt_sub_iff_add_lt']
  exact (lt_div_iff₀' (by norm_num : (0 : ℝ) < 610001)).mp error

theorem first_equivalent :
    (fun k : ℕ => minimumSide (k ^ 2 + 1) - k) ~[atTop]
      (fun k => sideCoefficient * (k : ℝ) ^ (-(2 / 5) : ℝ)) := by
  have pa : 0 < sideCoefficient := by unfold sideCoefficient; positivity
  have limit := first_limit.div_const sideCoefficient
  rw [div_self pa.ne'] at limit
  apply isEquivalent_of_tendsto_one
  apply limit.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  have pk : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [Pi.div_apply,Real.rpow_neg pk.le]
  field_simp

end SquarePacking.WastedSpace.Transition
