module

public import SquarePacking.WastedSpace.BelowInteger.WallLimits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform estimates at the last cut
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace SquarePacking.WastedSpace.BelowInteger

open Block

variable {ι : Type*} {l : Filter ι} {S t p g : ι → ℝ}

def change (t g : ℝ) := g - firstSlope t + 2 * κ (t ^ 4) g

namespace Scales

variable (h : Scales l S t p)
include h

theorem roof {χ : ι → ℝ}
    (hc : Tendsto (fun i => χ i / layer (S i) (t i) (p i)) l (𝓝 1))
    (r : Slope l t g) :
    Tendsto (fun i => height (χ i) (t i ^ 4) (S i) (g i) /
      layer (S i) (t i) (p i)) l (𝓝 1) := by
  have u := (hc.add (h.drift.mul (h.small.pow 2))).div r.factor one_ne_zero
  rw [zero_mul,add_zero,div_one] at u
  apply u.congr'
  filter_upwards [h.sizes,r.factor.eventually_const_lt zero_lt_one] with i hs hd
  obtain ⟨s,a,b,_⟩ := hs
  simp only [Pi.div_apply,height,layer]
  field_simp

theorem variation (r : Slope l t g) :
    Tendsto (fun i => change (t i) (g i) / t i ^ 2) l (𝓝 0) := by
  have u := (r.norm.sub h.first.norm).add ((r.bend.mul (h.small.pow 2)).const_mul 2)
  norm_num at u
  apply u.congr'
  filter_upwards [h.sizes] with i hs
  have := hs.2.1
  unfold change
  field_simp

/-- The wall cost contains u⁶ times the total change of slope. This needs
the advance estimate in addition to the leading slope asymptotic. -/
theorem bend_cost {α : ℝ} (pa : 0 < α) (r : Slope l t g)
    (range : ∀ᶠ i in l, g i ∈ Icc (firstSlope (t i)) (firstSlope (t i) +
      S i / (α * layer (S i) (t i) (p i)) * (2 * t i ^ 4))) :
    Tendsto (fun i => change (t i) (g i) * p i ^ 4 / t i ^ 3) l (𝓝 0) := by
  have u := ((h.many.pow 3).const_mul (2 / α)).add
    (((r.bend.mul h.small).mul (h.many.pow 4)).const_mul 2)
  norm_num at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
  · filter_upwards [h.sizes,range,r.bend.eventually_const_lt zero_lt_one] with i hs he hb
    have := hs.2.1
    have ck := (div_pos_iff_of_pos_right (by positivity)).mp hb
    have v : 0 ≤ change (t i) (g i) := add_nonneg (sub_nonneg.mpr he.1) (by positivity)
    positivity
  filter_upwards [h.sizes,range] with i hs he
  obtain ⟨s,a,b,_⟩ := hs
  have v := sub_le_iff_le_add'.mpr he.2
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_le_add_left v (2 * κ (t i ^ 4) (g i))) (by positivity : 0 ≤ p i ^ 4))
      (by positivity : 0 ≤ t i ^ 3)).trans_eq
  unfold layer
  field_simp

theorem end_width {Y : ι → ℝ} (r : Slope l t g)
    (hy : Tendsto (fun i => Y i / layer (S i) (t i) (p i)) l (𝓝 1)) (β : ℝ) :
    ∀ᶠ i in l, 2 * (1 / t i) ^ 2 + κ (t i ^ 4) (g i) * (β * layer (S i) (t i) (p i)) +
      pad (t i ^ 4) (g i) + g i * Y i ≤ 2 * margin (S i) (t i) (p i) := by
  have u := (((h.inv_height.const_mul 2).add ((r.bend.mul (h.small.pow 2)).mul_const β)).add
    (r.padding.mul h.inv_layer)).add (r.norm.mul hy)
  norm_num at u
  have e : Real.sqrt 2 < 8 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  filter_upwards [h.sizes,u.eventually_lt_const e] with i hs hi
  obtain ⟨s,a,b,_⟩ := hs
  have ph : 0 < layer (S i) (t i) (p i) := by unfold layer; positivity
  unfold margin
  field_simp at hi ⊢
  linarith only [hi]

theorem last_cut {χ : ι → ℝ} {α η : ℝ} (pa : 0 < α) (pe : 0 < η) (β : ℝ)
    (hc : Tendsto (fun i => χ i / layer (S i) (t i) (p i)) l (𝓝 1))
    (r : Slope l t g)
    (range : ∀ᶠ i in l, g i ∈ Icc (firstSlope (t i)) (firstSlope (t i) +
      S i / (α * layer (S i) (t i) (p i)) * (2 * t i ^ 4))) :
    ∀ᶠ i in l, marginTest (1 / t i) (χ i) (t i ^ 4) (S i) (margin (S i) (t i) (p i))
      (firstSlope (t i)) (g i) (β * layer (S i) (t i) (p i)) (η * reference (S i) (t i)) := by
  have hy := h.roof hc r
  have hv := h.variation r
  have hu := r.norm.add hv
  have hl := r.norm.sub hv
  rw [add_zero] at hu
  rw [sub_zero] at hl
  have rv : Slope l t (fun i => g i + change (t i) (g i)) :=
    ⟨r.pos,h.small,by simpa only [add_div] using hu⟩
  have roots : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
    constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),Real.sqrt_nonneg 2]
  filter_upwards [h.sizes,rv.factor.eventually_const_lt zero_lt_one,
    hl.eventually_const_lt roots.1,hu.eventually_lt_const roots.2,h.end_width r hy β,
    (h.right hy (h.bend_cost pa r range) hv).eventually_lt_const pe]
      with i hs hd low high wide cost
  obtain ⟨s,a,b,_⟩ := hs
  refine ⟨hd,?_,?_,wide,(div_le_iff₀ (by unfold reference; positivity)).mp cost.le⟩
  · simpa only [← sub_div,one_div,inv_pow,inv_mul_eq_div,change] using low.le
  · simpa only [← add_div,one_div,inv_pow,inv_mul_eq_div,change] using high.le

end Scales

end SquarePacking.WastedSpace.BelowInteger
