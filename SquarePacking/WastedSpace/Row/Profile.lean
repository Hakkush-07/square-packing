module

public import SquarePacking.WastedSpace.Transition.Upper
import Mathlib.Tactic.Linarith

/-! # The two competing waste coefficients on one integer interval -/

@[expose] public section
noncomputable section

open Filter Set Real
open scoped Topology

namespace SquarePacking.WastedSpace.Row

open FourAngles

/-- The normalized grid cost and the four-orientation cost, up to
the additive error on the scale k^(3/5). -/
def profile (k : ℕ) (r : ℝ) : ℝ :=
  2 * min (r * (k : ℝ) ^ (2 / 5 : ℝ)) (sideCoefficient * (1 - r) ^ (2 / 5 : ℝ))

theorem coefficient_eq {r : ℝ} (hr : r ≤ 1) :
    coefficientAt r = 2 * sideCoefficient * (1 - r) ^ (2 / 5 : ℝ) :=
  twice_coefficient (sub_nonneg.mpr hr)

theorem coefficient_le {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    coefficientAt r ≤ 2 * sideCoefficient := by
  rw [coefficient_eq hr.2]
  apply mul_le_of_le_one_right (by unfold sideCoefficient; positivity)
  exact rpow_le_one (sub_nonneg.mpr hr.2) (sub_le_self _ hr.1) (by norm_num)

theorem coefficient_continuous : Continuous coefficientAt := by
  unfold coefficientAt scaleFactor
  fun_prop

/-- It suffices to check a proposed uniform estimate along convergent
fractional parts. The integer parts may grow on any subsequence. -/
theorem uniform_of_sequences {Q : ℕ → ℝ → Prop}
    (test : ∀ {k : ℕ → ℕ} {r : ℕ → ℝ} {c : ℝ}, Tendsto k atTop atTop →
      (∀ j, r j ∈ Icc (0 : ℝ) 1) → c ∈ Icc (0 : ℝ) 1 →
      Tendsto r atTop (𝓝 c) → ∀ᶠ j in atTop, Q (k j) (r j)) :
    ∀ᶠ k in atTop, ∀ r ∈ Icc (0 : ℝ) 1, Q k r := by
  by_contra h
  rw [not_eventually,frequently_atTop] at h
  push Not at h
  choose k hk r hr bad using h
  obtain ⟨c,hc,φ,hφ,lim⟩ := isCompact_Icc.tendsto_subseq hr
  have grow : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  obtain ⟨j,good⟩ := (test (grow.comp hφ.tendsto_atTop) (fun j => hr (φ j)) hc lim).exists
  exact bad (φ j) good

/-- To bound the cost along a moving sequence from below, choose a
slightly larger reference fraction while retaining any strict slack. -/
theorem reference {c b : ℝ} (pc : 0 < c) (hc : c < 1) (hb : b < coefficientAt c) :
    ∃ a : ℝ, c < a ∧ a < 1 ∧ a / 2 < c ∧ b < coefficientAt a := by
  have exceed : ∀ᶠ a in 𝓝[>] c, c < a := self_mem_nhdsWithin
  have upper : ∀ᶠ a in 𝓝[>] c, a < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hc)
  have near : ∀ᶠ a in 𝓝[>] c, a < 2 * c :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith))
  have price := (coefficient_continuous.continuousWithinAt (s := Ioi c)
    (x := c)).eventually (lt_mem_nhds hb)
  obtain ⟨a,h,u,g,t⟩ := (exceed.and (upper.and (near.and price))).exists
  exact ⟨a,h,u,by linarith,t⟩

/-- At a positive limiting fractional part the grid price drops out.
The endpoint c = 1 is included, with limiting coefficient zero. -/
theorem profile_limit {r : ℕ → ℝ} {c : ℝ} (pc : 0 < c)
    (hr : ∀ᶠ k in atTop, r k ∈ Icc (0 : ℝ) 1) (lim : Tendsto r atTop (𝓝 c)) :
    Tendsto (fun k : ℕ => profile k (r k)) atTop (𝓝 (coefficientAt c)) := by
  have grow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have pos := half_pos pc
  apply (coefficient_continuous.continuousAt.tendsto.comp lim).congr'
  filter_upwards [hr,lim.eventually_const_le (half_lt_self pc),
    grow.eventually (eventually_ge_atTop (sideCoefficient / (c / 2)))] with k h near large
  have cap := coefficient_le h
  rw [coefficient_eq h.2] at cap
  have step := (div_le_iff₀' pos).mp large
  change sideCoefficient ≤ c / 2 * (k : ℝ) ^ (2 / 5 : ℝ) at step
  have cost := step.trans (mul_le_mul_of_nonneg_right near (by positivity))
  simp only [Function.comp_apply,coefficient_eq h.2,profile]
  rw [min_eq_right (by linarith only [cap,cost])]
  exact mul_assoc ..

end SquarePacking.WastedSpace.Row
