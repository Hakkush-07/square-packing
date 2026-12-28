module

public import SquarePacking.WastedSpace.BelowInteger.MarginLimits
public import SquarePacking.WastedSpace.BelowInteger.RowLimits
public import SquarePacking.WastedSpace.BelowInteger.RateLimits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cost of an end with a freely rounded intercept
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace SquarePacking.WastedSpace.BelowInteger

open Block

variable {ι : Type*} {l : Filter ι} {S t p g : ι → ℝ}

open Staircase

private theorem allowances {b : ℝ} (hb : 2 * Real.sqrt 2 < b) :
    ∃ α β γ η : ℝ, 0 < α ∧ α < 1 ∧ 1 < β ∧ 2 * Real.sqrt 2 * β < γ ∧
      0 < η ∧ γ / α + η < b := by
  have pb : 0 < b := lt_trans (by positivity) hb
  let η := (b - 2 * Real.sqrt 2) / (b + 10)
  have pe : 0 < η := div_pos (sub_pos.mpr hb) (by positivity)
  have eq : η * (b + 10) = b - 2 * Real.sqrt 2 := div_mul_cancel₀ _ (by positivity)
  have pa : 0 < 1 - η := sub_pos.mpr ((div_lt_one (by positivity)).mpr
    (by linarith [Real.sqrt_nonneg 2]))
  refine ⟨1 - η,1 + η,2 * Real.sqrt 2 + 4 * η,η,pa,by linarith,by linarith,?_,pe,?_⟩
  · have r : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith only [r,pe]
  rw [← lt_sub_iff_add_lt,div_lt_iff₀ pa]
  nlinarith only [pe,eq,sq_nonneg η]

namespace Scales

variable (h : Scales l S t p)
include h

private theorem budget {χ : ι → ℝ} {α γ η b : ℝ}
    (hc : Tendsto (fun i => χ i / layer (S i) (t i) (p i)) l (𝓝 1))
    (pa : 0 < α) (hb : γ / α + η < b) :
    ∀ᶠ i in l,
      (S i / (α * layer (S i) (t i) (p i)) + 1) * (γ * layer (S i) (t i) (p i) * t i ^ 2) +
        leftCost (1 / t i) (χ i) (t i ^ 4) (margin (S i) (t i) (p i)) (firstSlope (t i)) +
        η * reference (S i) (t i) ≤ b * reference (S i) (t i) := by
  have u := (((tendsto_const_nhds (x := γ / α)).add
    ((h.small.mul h.many).const_mul γ)).add (h.left hc)).add_const η
  simp only [mul_zero,add_zero] at u
  filter_upwards [h.sizes,u.eventually_lt_const hb] with i hs hi
  obtain ⟨s,a,b,_⟩ := hs
  apply (div_le_iff₀ (by unfold reference; positivity)).mp
  apply le_trans _ hi.le
  apply le_of_eq
  unfold layer reference
  field_simp

private theorem room :
    ∀ᶠ i in l, 2 ^ 34 ≤ 1 / t i ∧ 2 * (1 / t i) ^ 2 ≤ margin (S i) (t i) (p i) ∧
      3 * margin (S i) (t i) (p i) ≤ S i := by
  have u := ((h.small.pow 3).mul h.many).const_mul 12
  rw [mul_zero,mul_zero] at u
  filter_upwards [h.sizes,h.small.eventually_lt_const (by positivity : (0 : ℝ) < 1 / 2 ^ 34),
    h.inv_height.eventually_lt_const zero_lt_one,u.eventually_lt_const zero_lt_one]
    with i hs small wide base
  obtain ⟨s,a,b,_⟩ := hs
  have ph : 0 < layer (S i) (t i) (p i) := by unfold layer; positivity
  refine ⟨(le_div_iff₀ a).mpr ?_,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp small.le
  · unfold margin
    field_simp at wide ⊢
    linarith only [wide]
  · unfold margin layer
    field_simp
    linarith only [base]

/-- The number of turns can grow. The estimate is uniform in the residual
intercept after choosing the stack count in either of the two bands. -/
theorem ends {b : ℝ} (hb : 2 * Real.sqrt 2 < b) :
    ∀ᶠ i in l, ∀ χ ∈ Icc (layer (S i) (t i) (p i)) (layer (S i) (t i) (p i) + 1),
      Fits univ (trapezoid χ (t i ^ 4) (S i))
        (area χ (t i ^ 4) (S i) - b * reference (S i) (t i)) := by
  obtain ⟨α,β,γ,η,pa,sa,pb,pg,pe,cap⟩ := allowances hb
  have pc : 0 < γ := lt_trans (by have := zero_lt_one.trans pb; positivity) pg
  apply uniform_on _ (fun i => layer (S i) (t i) (p i))
  · exact Eventually.of_forall (fun i => ⟨le_rfl,le_add_of_nonneg_right zero_le_one⟩)
  intro χ ends
  have hc := h.relative ends
  have uniform : ∀ᶠ i in l,
      ∀ g ∈ Icc (firstSlope (t i)) (firstSlope (t i) +
        S i / (α * layer (S i) (t i) (p i)) * (2 * t i ^ 4)),
        Rates (t i ^ 4) g (jump (S i) (t i) (p i) (χ i)) (β * layer (S i) (t i) (p i))
          (α * layer (S i) (t i) (p i)) (2 * t i ^ 4)
          (γ * layer (S i) (t i) (p i) * t i ^ 2) ∧
        marginTest (1 / t i) (χ i) (t i ^ 4) (S i) (margin (S i) (t i) (p i))
          (firstSlope (t i)) g (β * layer (S i) (t i) (p i)) (η * reference (S i) (t i)) := by
    apply uniform_on _ (fun i => firstSlope (t i))
    · filter_upwards [h.sizes] with i hs
      obtain ⟨s,a,b,_⟩ := hs
      exact ⟨le_rfl,le_add_of_nonneg_right (by unfold layer; positivity)⟩
    intro g range
    have r : Slope l t g := ⟨h.first.pos,h.small,h.slope pa range⟩
    exact (h.rates r (h.jumps ends) sa pg).and (h.last_cut pa pe β hc r range)
  filter_upwards [h.sizes,ends,h.room,h.enough_rows ends,h.row_cap ends pa pb,
    h.budget hc pa cap,uniform] with i hs he hr big rows cost checks
  obtain ⟨s,a,b,_⟩ := hs
  have ph : 0 < layer (S i) (t i) (p i) := by unfold layer; positivity
  exact (end_bound (by positivity : 0 < t i ^ 4) (ph.le.trans he.1)
    (by unfold firstSlope; positivity : 0 < firstSlope (t i)) hr.1 hr.2.1 hr.2.2
    (mul_pos pa ph) (by positivity : 0 ≤ 2 * t i ^ 4)
    (by positivity : 0 ≤ γ * layer (S i) (t i) (p i) * t i ^ 2)
    big rows checks).lower (sub_le_sub_left cost _)

end Scales

end SquarePacking.WastedSpace.BelowInteger
