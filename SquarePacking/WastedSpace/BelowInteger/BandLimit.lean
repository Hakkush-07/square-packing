module

public import SquarePacking.WastedSpace.BelowInteger.MovingScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rounding the width of the two bands
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace SquarePacking.WastedSpace.BelowInteger

open Block

variable {ι : Type*} {l : Filter ι} {S t p g : ι → ℝ}

variable {L Δ : ι → ℝ}

namespace Optimal

variable (h : Optimal l L Δ t)
include h

theorem target :
    Tendsto (fun i => targetWidth (Δ i) (t i ^ 4) / (L i * t i ^ 2)) l
      (𝓝 (1 / (6 * Real.sqrt 2))) := by
  have e : Tendsto (fun i => t i ^ 4) l (𝓝 0) := by simpa using h.small.pow 4
  have u := (((h.small.mul h.gap).const_add 1).mul
    ((pitch_limit e).add_const 1)).div_const (12 * Real.sqrt 2)
  rw [zero_mul,add_zero,one_mul,show (1 + 1) / (12 * Real.sqrt 2) =
    1 / (6 * Real.sqrt 2) by ring] at u
  apply u.congr'
  filter_upwards [h.sizes] with i hs
  obtain ⟨hl,hd,_,ht,eq⟩ := hs
  have pos := sub_pos.mpr (pitch_gt (by positivity : 0 < t i ^ 4))
  have id : (pitch (t i ^ 4) + 1) * (pitch (t i ^ 4) - 1) = t i ^ 8 := by
    linarith only [pitch_sq (t i ^ 4)]
  unfold targetWidth
  rw [eq,← mul_div_assoc]
  field_simp
  exact id

theorem room : ∀ᶠ i in l, targetWidth (Δ i) (t i ^ 4) ≤ L i := by
  have u := h.target.mul (h.small.pow 2)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at u
  filter_upwards [h.sizes,u.eventually_lt_const zero_lt_one] with i hs hi
  obtain ⟨hl,_,_,ht,_⟩ := hs
  field_simp at hi
  exact hi.le

theorem width :
    Tendsto (fun i => bandWidth (L i) (Δ i) (t i ^ 4) / (L i * t i ^ 2)) l
      (𝓝 (1 / (6 * Real.sqrt 2))) := by
  have v : Tendsto (fun i => 1 / (L i * t i ^ 2)) l (𝓝 0) := by
    have u := (h.gap.mul (h.small.pow 5)).div_const (12 * Real.sqrt 2)
    rw [zero_mul,zero_div] at u
    apply u.congr'
    filter_upwards [h.sizes] with i hs
    obtain ⟨hl,hd,_,ht,eq⟩ := hs
    rw [eq]
    field_simp
  have up := h.target.add v
  rw [add_zero] at up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h.target up
  · filter_upwards [h.sizes,h.room] with i hs hi
    have := hs.1
    exact div_le_div_of_nonneg_right (band_width hi).1 (by positivity)
  filter_upwards [h.sizes,h.room] with i hs hi
  have := hs.1
  rw [← add_div]
  exact div_le_div_of_nonneg_right (band_width hi).2.le (by positivity)

theorem positive :
    ∀ᶠ i in l, 0 < bandWidth (L i) (Δ i) (t i ^ 4) := by
  filter_upwards [h.sizes,h.room] with i hs hi
  obtain ⟨_,hd,_,ht,_⟩ := hs
  exact lt_of_lt_of_le (div_pos (by positivity) (sub_pos.mpr (pitch_gt (by positivity))))
    (band_width hi).1

end Optimal

end SquarePacking.WastedSpace.BelowInteger
