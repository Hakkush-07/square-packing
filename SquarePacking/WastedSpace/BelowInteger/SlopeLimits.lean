module

public import SquarePacking.WastedSpace.BelowInteger.ScaleLimits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Small inclinations and a single change of slope
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace SquarePacking.WastedSpace.BelowInteger

open Block

variable {ι : Type*} {l : Filter ι} {S t p g : ι → ℝ}

structure Slope (l : Filter ι) (t g : ι → ℝ) : Prop where
  pos : ∀ᶠ i in l, 0 < t i
  small : Tendsto t l (𝓝 0)
  norm : Tendsto (fun i => g i / t i ^ 2) l (𝓝 (Real.sqrt 2))

theorem Scales.first (h : Scales l S t p) : Slope l t (fun i => firstSlope (t i)) := by
  have pos := h.sizes.mono fun i hi => hi.2.1
  refine ⟨pos,h.small,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [pos] with i hi
  exact (mul_div_cancel_right₀ _ (pow_ne_zero 2 hi.ne')).symm

theorem pitch_limit (hg : Tendsto g l (𝓝 0)) :
    Tendsto (fun i => pitch (g i)) l (𝓝 1) := by
  simpa [pitch] using ((tendsto_const_nhds (x := (1 : ℝ))).add (hg.pow 2)).sqrt

namespace Slope

theorem vanishes (h : Slope l t g) : Tendsto g l (𝓝 0) := by
  have u := h.norm.mul (h.small.pow 2)
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at u
  apply u.congr'
  filter_upwards [h.pos] with i hi
  exact div_mul_cancel₀ _ (pow_ne_zero 2 hi.ne')

theorem cosine (h : Slope l t g) : Tendsto (fun i => a (g i)) l (𝓝 1) := by
  have u := (tendsto_const_nhds (x := (1 : ℝ))).div
    (pitch_limit h.vanishes) one_ne_zero
  rw [div_one] at u
  exact u

theorem factor (h : Slope l t g) :
    Tendsto (fun i => d (t i ^ 4) (g i)) l (𝓝 1) := by
  simpa [d] using (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((h.small.pow 4).mul h.vanishes)

theorem deficit (h : Slope l t g) :
    Tendsto (fun i => q (g i) / t i ^ 4) l (𝓝 1) := by
  have v := pitch_limit h.vanishes
  have u := (h.norm.pow 2).div (v.mul (v.add (tendsto_const_nhds (x := 1)))) (by norm_num)
  norm_num at u
  apply u.congr'
  filter_upwards [h.pos] with i hi
  have := pitch_pos (g i)
  simp only [Pi.div_apply]
  unfold q a
  field_simp
  linarith only [pitch_sq (g i)]

theorem bend (h : Slope l t g) :
    Tendsto (fun i => κ (t i ^ 4) (g i) / t i ^ 4) l (𝓝 1) := by
  have u := (h.deficit.pow 2).mul h.factor
  rw [one_pow,one_mul] at u
  apply u.congr'
  filter_upwards [h.pos] with i hi
  rw [bend_eq]
  field_simp

theorem next (h : Slope l t g) :
    Slope l t (fun i => g i + κ (t i ^ 4) (g i)) := by
  refine ⟨h.pos,h.small,?_⟩
  have u := h.norm.add (h.bend.mul (h.small.pow 2))
  norm_num at u
  apply u.congr'
  filter_upwards [h.pos] with i hi
  field_simp

theorem padding (h : Slope l t g) :
    Tendsto (fun i => pad (t i ^ 4) (g i) / t i ^ 2) l (𝓝 (Real.sqrt 2)) := by
  have u := h.norm.add ((((pitch_limit h.vanishes).mul h.deficit).add h.bend).mul (h.small.pow 2))
  norm_num at u
  apply u.congr'
  filter_upwards [h.pos] with i hi
  have := pitch_pos (g i)
  unfold pad q a
  field_simp
  ring

theorem offset (h : Slope l t g) :
    Tendsto (fun i => (lift (t i ^ 4) (g i) + q (g i) * d (t i ^ 4) (g i)) / t i ^ 2)
      l (𝓝 (Real.sqrt 2)) := by
  have u := (h.factor.mul (h.norm.mul h.cosine)).add
    ((h.deficit.mul h.factor).mul (h.small.pow 2))
  norm_num at u
  apply u.congr'
  filter_upwards [h.pos] with i hi
  unfold lift
  field_simp

end Slope

end SquarePacking.WastedSpace.BelowInteger
