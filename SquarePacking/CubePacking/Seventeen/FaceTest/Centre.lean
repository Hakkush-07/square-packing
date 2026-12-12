module

public import SquarePacking.CubePacking.Seventeen.FaceTest.Inner
import SquarePacking.CubePacking.SideThree.Central

/-! # Four mutually incompatible misses at small centre coordinates -/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.FaceTest

open TwentyTwo Transverse

noncomputable section
open Nineteen Patch

structure Data (R : Mat) (x y z : ℝ) : Prop where
  frame : IsFrame R
  hy : 0 ≤ y
  hz : 0 ≤ z
  yx : y ≤ x
  zx : z ≤ x
  wall : x ≤ 1 / 2 + margin R 0
  height : z ≤ 1 / 2
  face : Inside R (x - 1 / 2) y z
  yp : ¬ Inside R x (y - 1 / 2) z
  ym : ¬ Inside R x (y + 1 / 2) z
  zp : ¬ Inside R x y (z - 1 / 2)
  shift : ¬ ShiftHit R x y z

def Hit (R : Mat) (x y z : ℝ) : Prop :=
  ∃ p r : ℝ, (|p| ≤ 7 / 40 ∧ r = 0 ∨ |p| ≤ 93 / 500 ∧ r = 1 / 10) ∧
    (Inside R (x - 1 / 2 - r) (y-p) (z+1/2) ∨ Inside R (x - 1 / 2 - r) (y-p) (z-1/2))

variable {R : Mat} {x y z : ℝ} (h : Data R x y z)
include h

theorem centre (hx : x ≤ 2 / 5) (hp : ¬Inside R (x-1/2) y (z-1/2))
    (hm : ¬Inside R (x-1/2) y (z+1/2)) : Hit R x y z := by
  have hr := h.frame
  have alt := inner_bound hx h.hy h.hz h.yx h.zx
    (lt_of_not_ge fun e => h.yp (inside_ball hr (by linarith)))
    (lt_of_not_ge fun e => h.zp (inside_ball hr (by linarith)))
    (lt_of_not_ge fun e => hp (inside_ball hr (by linarith)))
    (lt_of_not_ge fun e => h.shift (.inl (inside_ball hr (by linarith))))
  rcases alt with ⟨h₀,hs⟩ | he
  · exfalso
    exact four_misses_impossible hr h.hy h.hz (x := x) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
      (by linarith only [hs]) (inside_ball hr h₀) h.face h.yp h.ym hp hm
  · refine ⟨min y (7/40),0,.inl ⟨?_,rfl⟩,?_⟩
    · rw [abs_of_nonneg (le_min h.hy (by norm_num))]
      exact min_le_right _ _
    · rw [sub_zero,show z - 1 / 2 = z + 1 / 2 - 1 by ring]
      exact chord_hits_207 hr (by linarith only [he]) (by linarith [h.hz])
        (by linarith [h.height])

end

end SquarePacking.CubePacking.Seventeen.FaceTest
