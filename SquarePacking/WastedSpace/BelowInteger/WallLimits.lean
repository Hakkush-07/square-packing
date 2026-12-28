module

public import SquarePacking.WastedSpace.BelowInteger.SlopeLimits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two margins cost a vanishing fraction of the end budget
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace SquarePacking.WastedSpace.BelowInteger

open Block

variable {ι : Type*} {l : Filter ι} {S t p g : ι → ℝ}

namespace Scales

variable (h : Scales l S t p)
include h

theorem inv_width :
    Tendsto (fun i => 1 / (layer (S i) (t i) (p i) * t i ^ 2)) l (𝓝 0) := by
  have u := h.inv_height.mul (h.small.pow 2)
  rw [zero_mul] at u
  apply u.congr'
  filter_upwards [h.sizes] with i hs
  obtain ⟨s,a,b,_⟩ := hs
  unfold layer
  field_simp

/-- Width W pays for the incomplete row. T measures the discarded tip. -/
theorem wall {Y V W T e : ι → ℝ} {w v : ℝ}
    (hy : Tendsto (fun i => Y i / layer (S i) (t i) (p i)) l (𝓝 1))
    (hv : Tendsto (fun i => V i * p i ^ 4 / t i ^ 3) l (𝓝 0))
    (hw : Tendsto (fun i => W i / (layer (S i) (t i) (p i) * t i ^ 2)) l (𝓝 w))
    (ht : Tendsto (fun i => T i / (layer (S i) (t i) (p i) * t i ^ 2)) l (𝓝 v))
    (he : Tendsto e l (𝓝 1)) :
    Tendsto (fun i => (wallCost (1 / t i) (Y i) (V i) (W i) +
      t i ^ 4 * T i ^ 2 / (2 * e i)) / reference (S i) (t i)) l (𝓝 0) := by
  have u := ((((((h.many.pow 4).mul h.small).const_mul 114).add
    ((hy.mul h.many).const_mul 228)).add hv).add (hw.mul (h.small.mul h.many))).add
      (((ht.pow 2).mul (h.small.mul (h.drift.pow 2))).div (he.const_mul 2) (by norm_num))
  simp only [mul_zero,zero_mul,add_zero,zero_div] at u
  apply u.congr'
  filter_upwards [h.sizes,he.eventually_const_lt zero_lt_one] with i hs hi
  obtain ⟨s,a,b,eq⟩ := hs
  have width : S i = 1 / (t i ^ 5 * p i ^ 4) :=
    (eq_div_iff (by positivity)).mpr (by linarith only [eq])
  simp only [Pi.div_apply,wallCost,layer,reference,width]
  field_simp

theorem left {χ : ι → ℝ}
    (hc : Tendsto (fun i => χ i / layer (S i) (t i) (p i)) l (𝓝 1)) :
    Tendsto (fun i => leftCost (1 / t i) (χ i) (t i ^ 4) (margin (S i) (t i) (p i))
      (firstSlope (t i)) / reference (S i) (t i)) l (𝓝 0) := by
  have hw : Tendsto (fun i => (margin (S i) (t i) (p i) + firstSlope (t i) * χ i) /
      (layer (S i) (t i) (p i) * t i ^ 2)) l (𝓝 (4 + Real.sqrt 2)) := by
    have u := (tendsto_const_nhds (x := (4 : ℝ))).add (h.first.norm.mul hc)
    rw [mul_one] at u
    apply u.congr'
    filter_upwards [h.sizes] with i hs
    obtain ⟨s,a,b,_⟩ := hs
    unfold margin layer
    field_simp
  exact h.wall (V := fun _ => 0) hc (by simpa using
    (tendsto_const_nhds (x := (0 : ℝ)) (f := l))) hw hw h.first.factor

theorem right {Y V : ι → ℝ}
    (hy : Tendsto (fun i => Y i / layer (S i) (t i) (p i)) l (𝓝 1))
    (hv : Tendsto (fun i => V i * p i ^ 4 / t i ^ 3) l (𝓝 0))
    (small : Tendsto (fun i => V i / t i ^ 2) l (𝓝 0)) :
    Tendsto (fun i => (wallCost (1 / t i) (Y i) (V i)
        (2 * margin (S i) (t i) (p i) + 1 + V i * Y i) +
        t i ^ 4 * (2 * margin (S i) (t i) (p i) + 1) ^ 2 / 2) /
      reference (S i) (t i)) l (𝓝 0) := by
  have ht : Tendsto (fun i => (2 * margin (S i) (t i) (p i) + 1) /
      (layer (S i) (t i) (p i) * t i ^ 2)) l (𝓝 8) := by
    have u := (tendsto_const_nhds (x := (8 : ℝ))).add h.inv_width
    rw [add_zero] at u
    apply u.congr'
    filter_upwards [h.sizes] with i hs
    obtain ⟨s,a,b,_⟩ := hs
    unfold margin layer
    field_simp
    ring
  have hw : Tendsto (fun i => (2 * margin (S i) (t i) (p i) + 1 + V i * Y i) /
      (layer (S i) (t i) (p i) * t i ^ 2)) l (𝓝 8) := by
    have u := ht.add (small.mul hy)
    rw [zero_mul,add_zero] at u
    simpa only [div_mul_div_comm, mul_comm (t _ ^ 2), ← add_div] using u
  simpa only [mul_one] using h.wall hy hv hw ht (tendsto_const_nhds (x := (1 : ℝ)))

end Scales

end SquarePacking.WastedSpace.BelowInteger
