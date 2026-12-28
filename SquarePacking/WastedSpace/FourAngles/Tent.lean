module

public import SquarePacking.WastedSpace.FourAngles.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The ramp and tent on the clipped horizontal coordinate -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

def clip (f : Frame) (x : ℝ) := min 1 (max 0 (f.t * x))
def up (f : Frame) := 1 + eta f / repeats f
def down (f : Frame) := 1 + repeats f / eta f
def peak (f : Frame) := 1 / up f
def ramp (f : Frame) (x : ℝ) := 1 - clip f x
def tent (f : Frame) (x : ℝ) := min (up f * clip f x) (down f * (1 - clip f x))

variable (f : Frame)

theorem clip_range (x : ℝ) : clip f x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

theorem clip_eq {x : ℝ} (a : 0 ≤ x) (b : f.t * x ≤ 1) : clip f x = f.t * x := by
  rw [clip,max_eq_right (mul_nonneg f.ht.le a),min_eq_right b]

theorem clip_diff {x y : ℝ} (xy : x ≤ y) :
    0 ≤ clip f y - clip f x ∧ clip f y - clip f x ≤ f.t * (y-x) := by
  have a := mul_le_mul_of_nonneg_left xy f.ht.le
  unfold clip
  constructor
  · exact sub_nonneg.mpr (min_le_min le_rfl (max_le_max le_rfl a))
  · simp only [min_def,max_def]
    split_ifs <;> linarith

theorem upN : (repeats f : ℝ) * up f = repeats f + eta f := by
  rw [up,mul_add,mul_one,mul_div_cancel₀ _ (N_pos f).ne']

theorem downE : down f * eta f = eta f + repeats f := by
  rw [down,add_mul,one_mul,div_mul_cancel₀ _ (eta_pos f).ne']

theorem up_pos : 1 < up f := lt_add_of_pos_right _ (div_pos (eta_pos f) (N_pos f))
theorem down_pos : 1 < down f := lt_add_of_pos_right _ (div_pos (N_pos f) (eta_pos f))

theorem peak_range : peak f ∈ Ioo (0 : ℝ) 1 :=
  ⟨one_div_pos.mpr (zero_lt_one.trans (up_pos f)),
    (div_lt_iff₀ (zero_lt_one.trans (up_pos f))).mpr (by simpa using up_pos f)⟩

theorem peak_up : peak f * up f = 1 := one_div_mul_cancel (zero_lt_one.trans (up_pos f)).ne'

theorem peak_down : (1 - peak f) * down f = 1 := by
  apply mul_right_cancel₀ (eta_pos f).ne'
  have a : peak f * (repeats f + eta f) = repeats f := by
    rw [← upN f, mul_left_comm, peak_up, mul_one]
  rw [mul_assoc,downE]
  linarith only [a]

theorem tent_range (x : ℝ) : tent f x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨lo,hi⟩ := clip_range f x
  have a := (zero_lt_one.trans (up_pos f)).le
  have b := (zero_lt_one.trans (down_pos f)).le
  refine ⟨le_min (mul_nonneg a lo) (mul_nonneg b (sub_nonneg.mpr hi)), ?_⟩
  rcases le_total (clip f x) (peak f) with h | h
  · exact min_le_of_left_le (by linarith only [mul_le_mul_of_nonneg_left h a,peak_up f])
  · exact min_le_of_right_le (by linarith only [mul_le_mul_of_nonneg_left h b,peak_down f])

theorem tent_diff {x y : ℝ} (xy : x ≤ y) :
    -(down f * (clip f y - clip f x)) ≤ tent f y - tent f x ∧
    tent f y - tent f x ≤ up f * (clip f y - clip f x) := by
  have a := mul_nonneg (zero_lt_one.trans (up_pos f)).le (clip_diff f xy).1
  have b := mul_nonneg (zero_lt_one.trans (down_pos f)).le (clip_diff f xy).1
  unfold tent
  simp only [min_def]
  split_ifs <;> constructor <;> linarith

end SquarePacking.WastedSpace.FourAngles
