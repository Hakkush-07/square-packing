module

public import SquarePacking.WastedSpace.FourAngles.Pulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

/-! # The cuts after a succession of ramp and tent layers -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

/-- Vertical displacement below the line y = sx. -/
structure Profile (f : Frame) where
  V : ℝ → ℝ
  zero : V 0 = 0
  diff : ∀ {x y : ℝ}, x ≤ y → V y - V x ∈ Icc 0 (f.p * (y - x))
  size : ∀ x, f.p * V x ≤ 4 * xi f
  cont : Continuous V

variable {f : Frame}

def shape (f : Frame) (v : ℝ) (j : ℕ) (e x : ℝ) :=
  (v + j + e) * clip f x - j * tent f x

def profile (h : Scale f) {v : ℝ} (hv : v ∈ Icc (eta f) (2 * eta f))
    {j : ℕ} (hj : j ≤ repeats f) {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1) : Profile f where
  V := shape f v j e
  zero := by
    have a : 0 ≤ down f := by linarith [down_pos f]
    simp [shape,clip,tent,min_eq_left a]
  diff := by
    intro x y xy
    have a : (j : ℝ) ≤ repeats f := by exact_mod_cast hj
    have j₀ := Nat.cast_nonneg (α := ℝ) j
    have b := mul_le_mul_of_nonneg_left (tent_diff f xy).2 j₀
    have c := mul_le_mul_of_nonneg_left (tent_diff f xy).1 j₀
    have d : (j : ℝ) * up f ≤ v + j + e := by
      linarith only [hv.1,he.1,upN f,
        mul_le_mul_of_nonneg_right a (sub_nonneg.mpr (up_pos f).le)]
    have g : v + j + e + j * down f ≤ 3 + (repeats f : ℝ) * (1 + down f) := by
      linarith only [hv.2,he.2,h.tiny,a,
        mul_le_mul_of_nonneg_right a (zero_lt_one.trans (down_pos f)).le]
    have p : 0 ≤ 3 + (repeats f : ℝ) * (1 + down f) := by
      linarith [mul_nonneg (N_pos f).le (show 0 ≤ 1 + down f by linarith [down_pos f])]
    obtain ⟨lo,hi⟩ := clip_diff f xy
    unfold shape
    constructor
    · linarith only [b,mul_le_mul_of_nonneg_right d lo]
    · linarith only [c,mul_le_mul g hi lo p,
        mul_le_mul_of_nonneg_right (slope_scale h) (sub_nonneg.mpr xy)]
  size := by
    intro x
    have a : 0 ≤ v + j + e := by linarith [hv.1,eta_pos f,Nat.cast_nonneg (α := ℝ) j,he.1]
    have b : shape f v j e x ≤ 3 + (repeats f : ℝ) := by
      unfold shape
      linarith only [mul_le_of_le_one_right a (clip_range f x).2,hv.2,h.tiny,he.2,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (tent_range f x).1,
        show (j : ℝ) ≤ repeats f by exact_mod_cast hj]
    linarith only [mul_le_mul_of_nonneg_left b f.pnn, h.px,Np f,f.pp]
  cont := by unfold shape tent clip; fun_prop

namespace Profile

variable (g : Profile f)

def F (x : ℝ) := f.s * x - g.V x
def Y (z : Point) := z.2 - g.F z.1

theorem mono : Monotone g.V := fun _ _ h => sub_nonneg.mp (g.diff h).1

theorem bounds {x y : ℝ} (xy : x ≤ y) :
    g.F x ≤ g.F y ∧ g.F y - g.F x ≤ f.s * (y-x) := by
  unfold F
  constructor <;> linarith only [(g.diff xy).1,(g.diff xy).2,
    mul_le_mul_of_nonneg_right f.slo (sub_nonneg.mpr xy)]

theorem F_range {x : ℝ} (xp : 0 ≤ x) : g.F x ∈ Icc 0 (f.s * x) := by
  have a := g.bounds xp
  simpa [F,g.zero] using And.intro a.1 a.2

theorem F_near {x y d : ℝ} (a : x ≤ y + d) (dp : 0 ≤ d) :
    g.F x ≤ g.F y + f.s * d := by
  linarith only [(g.bounds a).1,(g.bounds (le_add_of_nonneg_right dp : y ≤ y+d)).2]

end Profile

end SquarePacking.WastedSpace.FourAngles
