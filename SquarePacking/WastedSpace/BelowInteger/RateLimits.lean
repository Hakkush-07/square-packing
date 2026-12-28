module

public import SquarePacking.WastedSpace.BelowInteger.SlopeLimits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The advance and cost of each step on the chosen scales
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace SquarePacking.WastedSpace.BelowInteger

open Block

variable {ι : Type*} {l : Filter ι} {S t p g : ι → ℝ}

namespace Scales

variable {j : ι → ℕ} {β : ℝ} (h : Scales l S t p) (r : Slope l t g)
  (jump_limit : Tendsto (fun i => (j i : ℝ) /
    (layer (S i) (t i) (p i) * t i ^ 4)) l (𝓝 1))
include h r

include jump_limit in
theorem order :
    ∀ᶠ i in l, t i ^ 4 ≤ (j i * q (g i + κ (t i ^ 4) (g i)) - κ (t i ^ 4) (g i)) *
      d (t i ^ 4) (g i + κ (t i ^ 4) (g i)) := by
  have u := ((jump_limit.mul r.next.deficit).sub (r.bend.mul h.inv_height)).mul r.next.factor
  norm_num at u
  filter_upwards [h.sizes,h.inv_height.eventually_lt u zero_lt_one] with i hs hi
  obtain ⟨s,a,b,_⟩ := hs
  have ph : 0 < layer (S i) (t i) (p i) := by unfold layer; positivity
  field_simp at hi
  linarith only [hi]

include jump_limit in
theorem advance (β : ℝ) :
    Tendsto (fun i => progress (t i ^ 4) (g i) (β * layer (S i) (t i) (p i)) (j i) /
      layer (S i) (t i) (p i)) l (𝓝 1) := by
  have u := (((((jump_limit.mul r.factor).mul r.cosine).sub
    ((r.offset.mul (h.small.pow 2)).mul h.inv_height)).sub
    ((r.padding.mul (h.small.pow 2)).mul h.inv_layer)).sub h.inv_layer).sub
    ((r.bend.mul (h.small.pow 4)).mul_const β)
  norm_num at u
  apply u.congr'
  filter_upwards [h.sizes] with i hs
  obtain ⟨s,a,b,_⟩ := hs
  have ph : 0 < layer (S i) (t i) (p i) := by unfold layer; positivity
  unfold progress
  field_simp

theorem cost (β : ℝ) :
    Tendsto (fun i => stepCost (t i ^ 4) (g i) (β * layer (S i) (t i) (p i)) /
      (layer (S i) (t i) (p i) * t i ^ 2)) l (𝓝 (2 * Real.sqrt 2 * β)) := by
  have u := ((((r.padding.const_mul β).add
    ((r.deficit.const_mul β).mul r.offset)).add
    (((h.small.pow 2).mul h.inv_layer).div (r.next.factor.const_mul 2) (by norm_num))).add
    ((((r.padding.mul r.offset).mul (h.small.pow 2)).mul h.inv_layer).div
      r.factor one_ne_zero)).add ((((h.small.pow 6).mul (r.padding.pow 2)).mul
        h.inv_layer).div (r.factor.const_mul 2) (by norm_num))
  simp only [zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 6 ≠ 0),
    mul_one,mul_zero,zero_mul,zero_div,add_zero] at u
  rw [show 2 * Real.sqrt 2 * β = β * Real.sqrt 2 + β * Real.sqrt 2 by ring]
  apply u.congr'
  filter_upwards [h.sizes,r.factor.eventually_const_lt zero_lt_one,
    r.next.factor.eventually_const_lt zero_lt_one] with i hs hd hn
  obtain ⟨s,a,b,_⟩ := hs
  have ph : 0 < layer (S i) (t i) (p i) := by unfold layer; positivity
  simp only [Pi.div_apply,stepCost]
  field_simp

include jump_limit in
theorem rates {α γ : ℝ} (small : α < 1) (large : 2 * Real.sqrt 2 * β < γ) :
    ∀ᶠ i in l, Rates (t i ^ 4) (g i) (j i) (β * layer (S i) (t i) (p i))
      (α * layer (S i) (t i) (p i)) (2 * t i ^ 4)
      (γ * layer (S i) (t i) (p i) * t i ^ 2) := by
  filter_upwards [h.sizes,r.factor.eventually_const_lt zero_lt_one,
    r.next.factor.eventually_const_lt zero_lt_one,r.bend.eventually_lt_const one_lt_two,
    h.order r jump_limit,(h.advance r jump_limit β).eventually_const_lt small,
    (h.cost r β).eventually_lt_const large] with i hs hd hn hb ho ha hc
  obtain ⟨s,a,b,_⟩ := hs
  have ph : 0 < layer (S i) (t i) (p i) := by unfold layer; positivity
  refine ⟨hd,hn,(div_le_iff₀ (by positivity)).mp hb.le,ho,(le_div_iff₀ ph).mp ha.le,?_⟩
  rw [mul_assoc γ]
  exact (div_le_iff₀ (by positivity)).mp hc.le

end Scales

end SquarePacking.WastedSpace.BelowInteger
