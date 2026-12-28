module

public import SquarePacking.WastedSpace.FourAngles.Tent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Slot intervals and variation of the reset thickness -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

structure Pulse (f : Frame) where
  u : ℝ → ℝ
  a : ℝ
  range : ∀ x, u x ∈ Icc (0 : ℝ) 1
  peak_at : u (a * f.m) = 1
  limits : a ∈ Icc (0 : ℝ) (1 - f.t)
  lip : ∀ {x y : ℝ}, x ≤ y → |u y - u x| ≤ f.p * (y-x)
  active : ∀ {x r : ℝ}, 0 < x → f.t * x < 1 →
    (r < u x ↔ a * r < f.t * x ∧ f.t * x < 1 - (1-a) * r)

variable {f : Frame}

theorem N_one (f : Frame) : 1 ≤ (repeats f : ℝ) := by
  have h : 0 < repeats f := by exact_mod_cast N_pos f
  exact_mod_cast (show 1 ≤ repeats f from h)

theorem up_le (f : Frame) : up f ≤ 2 := by
  unfold up
  have a := (div_le_iff₀ (N_pos f)).mpr
    (show eta f ≤ 1 * repeats f by linarith [eta_le f,N_one f])
  linarith

theorem xi_le (f : Frame) : xi f ≤ eta f := by
  have a := pow_le_pow_left₀ (eta_pos f).le (eta_le f) 2
  unfold xi
  linarith only [mul_le_mul_of_nonneg_left a (eta_pos f).le,eta_pos f]

theorem slope_scale (h : Scale f) :
    (3 + (repeats f : ℝ) * (1 + down f)) * f.t ≤ f.p := by
  have a : (1 + down f) * xi f ≤ 4 * eta f := by
    unfold xi
    linarith only [mul_le_mul_of_nonneg_right (N_bounds f).2 (eta_pos f).le,
      congrArg (fun z => z * eta f ^ 2) (downE f),
      show eta f ^ 3 ≤ eta f from xi_le f]
  have pos : 0 ≤ 1 + down f := by linarith [down_pos f]
  have b := mul_le_mul_of_nonneg_left (Np f) pos
  have c : (3 + (repeats f : ℝ) * (1 + down f)) * f.p ≤ 1 := by
    linarith only [a,b,h.tiny,f.psmall]
  linarith only [mul_le_mul_of_nonneg_right c f.pnn,
    mul_le_mul_of_nonneg_left (t_p2 f) (show 0 ≤ 3 + (repeats f : ℝ) * (1 + down f) by
      linarith [mul_nonneg (N_pos f).le pos])]

theorem down_t (h : Scale f) : down f * f.t ≤ f.p := by
  have a := mul_le_mul_of_nonneg_right (N_one f)
    (mul_nonneg (zero_lt_one.trans (down_pos f)).le f.ht.le)
  linarith only [slope_scale h,a,f.ht,mul_nonneg (N_pos f).le f.ht.le]

def rampPulse (f : Frame) : Pulse f where
  u := ramp f
  a := 0
  range x := by
    unfold ramp
    constructor <;> linarith [(clip_range f x).1,(clip_range f x).2]
  peak_at := by simp [ramp,clip]
  limits := ⟨le_rfl, by linarith [f.small]⟩
  lip := by
    intro x y xy
    unfold ramp
    obtain ⟨a,b⟩ := clip_diff f xy
    rw [abs_le]
    constructor <;> linarith only [a,b,mul_le_mul_of_nonneg_right
      (show f.t ≤ f.p by linarith [f.t_le,f.ht]) (sub_nonneg.mpr xy)]
  active := by
    intro x r xp xt
    rw [ramp,clip_eq f xp.le xt.le]
    constructor
    · intro a
      constructor <;> linarith [mul_pos f.ht xp]
    · rintro ⟨_,b⟩
      linarith

def tentPulse (h : Scale f) : Pulse f where
  u := tent f
  a := peak f
  range := tent_range f
  peak_at := by
    have a : f.t * (peak f * f.m) = peak f := by rw [mul_left_comm,h.tm,mul_one]
    rw [tent,clip_eq f (mul_nonneg (peak_range f).1.le (Nat.cast_nonneg _))
      (a.le.trans (peak_range f).2.le),a]
    rw [mul_comm,peak_up,mul_comm,peak_down,min_self]
  limits := by
    refine ⟨(peak_range f).1.le,?_⟩
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans (down_pos f))
    linarith only [peak_down f, down_t h, f.psmall]
  lip := by
    intro x y xy
    obtain ⟨a,b⟩ := tent_diff f xy
    have u := mul_le_mul (up_le f) (clip_diff f xy).2 (clip_diff f xy).1 (by norm_num)
    have d := mul_le_mul_of_nonneg_left (clip_diff f xy).2 (zero_lt_one.trans (down_pos f)).le
    rw [abs_le]
    constructor <;> linarith only [a,b,u,d,
      mul_le_mul_of_nonneg_right (down_t h) (sub_nonneg.mpr xy),
      mul_le_mul_of_nonneg_right (show 2*f.t ≤ f.p by linarith [f.ht,f.t_le]) (sub_nonneg.mpr xy)]
  active := by
    intro x r xp xt
    rw [tent,clip_eq f xp.le xt.le,lt_min_iff]
    apply and_congr
    · rw [← mul_lt_mul_iff_right₀ (peak_range f).1,← mul_assoc,peak_up,one_mul]
    · rw [← mul_lt_mul_iff_right₀ (sub_pos.mpr (peak_range f).2),
        ← mul_assoc,peak_down,one_mul]
      constructor <;> intro <;> linarith

end SquarePacking.WastedSpace.FourAngles
