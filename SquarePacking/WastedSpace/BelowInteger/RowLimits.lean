module

public import SquarePacking.WastedSpace.BelowInteger.SlopeLimits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rounding the first row count and its increment
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace SquarePacking.WastedSpace.BelowInteger

open Block

variable {ι : Type*} {l : Filter ι} {S t p g : ι → ℝ}

def startRows (S t p χ : ℝ) := initial χ (t ^ 4) (margin S t p) (firstSlope t)
def jump (S t p χ : ℝ) := increment (startRows S t p χ) (firstSlope t)

namespace Scales

variable {χ : ι → ℝ} (h : Scales l S t p)
  (ends : ∀ᶠ i in l, χ i ∈ Icc (layer (S i) (t i) (p i)) (layer (S i) (t i) (p i) + 1))
include h ends

theorem rows :
    Tendsto (fun i => (startRows (S i) (t i) (p i) (χ i) : ℝ) / layer (S i) (t i) (p i))
      l (𝓝 1) := by
  have u := ((h.relative ends).add ((tendsto_const_nhds (x := (4 : ℝ))).mul
    (h.small.pow 6))).div h.first.factor one_ne_zero
  norm_num at u
  have initial_limit : Tendsto (fun i =>
      (χ i + t i ^ 4 * margin (S i) (t i) (p i)) / d (t i ^ 4) (firstSlope (t i)) /
        layer (S i) (t i) (p i)) l (𝓝 1) := by
    apply u.congr'
    filter_upwards [h.sizes,h.first.factor.eventually_const_lt zero_lt_one] with i hs hd
    obtain ⟨s,a,b,_⟩ := hs
    simp only [Pi.div_apply,margin,layer]
    field_simp
  have up := initial_limit.add h.inv_layer
  rw [add_zero] at up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' initial_limit up
  · filter_upwards [h.sizes] with i hs
    obtain ⟨s,a,b,_⟩ := hs
    exact div_le_div_of_nonneg_right (Nat.le_ceil _) (by unfold layer; positivity)
  filter_upwards [h.sizes,ends,h.first.factor.eventually_const_lt zero_lt_one] with i hs he hd
  obtain ⟨s,a,b,_⟩ := hs
  have ph : 0 < layer (S i) (t i) (p i) := by unfold layer; positivity
  have px := ph.le.trans he.1
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ ph.le
  exact (Nat.ceil_lt_add_one (by unfold margin; positivity)).le

theorem row_deficit :
    Tendsto (fun i => startRows (S i) (t i) (p i) (χ i) * q (firstSlope (t i)) /
      (layer (S i) (t i) (p i) * t i ^ 4)) l (𝓝 1) := by
  simpa only [div_mul_div_comm,one_mul] using (h.rows ends).mul h.first.deficit

theorem enough_rows :
    ∀ᶠ i in l, 2 ≤ startRows (S i) (t i) (p i) (χ i) * q (firstSlope (t i)) := by
  have u := (tendsto_const_nhds (x := (2 : ℝ))).mul h.inv_height
  rw [mul_zero] at u
  filter_upwards [h.sizes,u.eventually_lt (h.row_deficit ends) zero_lt_one] with i hs hi
  obtain ⟨s,a,b,_⟩ := hs
  rw [← mul_div_assoc,mul_one] at hi
  exact ((div_lt_div_iff_of_pos_right (by unfold layer; positivity)).mp hi).le

theorem jumps :
    Tendsto (fun i => (jump (S i) (t i) (p i) (χ i) : ℝ) /
      (layer (S i) (t i) (p i) * t i ^ 4)) l (𝓝 1) := by
  have low := (h.row_deficit ends).sub ((tendsto_const_nhds (x := (3 : ℝ))).mul h.inv_height)
  rw [mul_zero,sub_zero] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low (h.row_deficit ends)
  · filter_upwards [h.sizes] with i hs
    obtain ⟨s,a,b,_⟩ := hs
    rw [← mul_div_assoc,mul_one,← sub_div]
    apply div_le_div_of_nonneg_right _ (by unfold layer; positivity)
    unfold jump increment
    linarith only [Nat.lt_floor_add_one
      (startRows (S i) (t i) (p i) (χ i) * q (firstSlope (t i)) - 2)]
  filter_upwards [h.sizes,h.enough_rows ends] with i hs hi
  obtain ⟨s,a,b,_⟩ := hs
  exact div_le_div_of_nonneg_right
    ((Nat.floor_le (sub_nonneg.mpr hi)).trans (sub_le_self _ (by norm_num)))
    (by unfold layer; positivity)

theorem row_cap {α β : ℝ} (pa : 0 < α) (pb : 1 < β) :
    ∀ᶠ i in l, startRows (S i) (t i) (p i) (χ i) +
      (S i / (α * layer (S i) (t i) (p i)) + 1) * jump (S i) (t i) (p i) (χ i) ≤
        β * layer (S i) (t i) (p i) := by
  have u := (h.rows ends).add ((((h.drift.mul (h.small.pow 2)).div_const α).add
    (h.small.pow 4)).mul (h.jumps ends))
  norm_num at u
  filter_upwards [h.sizes,u.eventually_lt_const pb] with i hs hi
  obtain ⟨s,a,b,_⟩ := hs
  apply (div_le_iff₀ (by unfold layer; positivity)).mp
  apply le_trans _ hi.le
  apply le_of_eq
  unfold layer
  field_simp

end Scales

end SquarePacking.WastedSpace.BelowInteger
