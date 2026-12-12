module

public import SquarePacking.CubePacking.Seventeen.FaceTest.Inner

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

private theorem missed {R : Mat} {u v w : ℝ} (h : ¬Inside R u v w) :
    ∃ j, 1 / 2 < |slab R u v w j| := by simpa [Inside, slab] using h

private theorem mixed {R : Mat} (hr : IsFrame R) {x p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : (x - 1 / 4) ^ 2 + (p + 1 / 4) ^ 2 + (q + 1 / 4) ^ 2 ≤ 1 / 4)
    {u v : ℝ} (hu : |u| ≤ 1 / 2) (hv : |v| ≤ 1 / 2) {j k : Axis}
    (hj : 1 / 2 < |slab R x (p - u) q j|) (hk : 1 / 2 < |slab R (x - 1 / 2) p (q - v) k|) :
    j ≠ k := by
  rintro rfl
  have ha := abs_le.mp hu
  have hb := abs_le.mp hv
  have hd : |slab R x (p - u) q j - slab R (x - 1 / 2) p (q - v) j| ≤ 1 := by
    have h := inside_ball hr (u := 1 / 4) (v := -u / 2) (w := v / 2)
      (by linarith only [sq_within (x := -u / 2) (r := 1 / 4) (by linarith) (by linarith),
        sq_within (x := v / 2) (r := 1 / 4) (by linarith) (by linarith)]) j
    unfold slab
    rw [abs_le] at h ⊢
    constructor <;> linarith
  have hc := inside_ball hr (u := x - 1 / 4) (v := p - u / 2) (w := q - v / 2)
    (by linarith only [hs, sq_within (x := p - u / 2) (r := p + 1 / 4)
          (by linarith) (by linarith),
        sq_within (x := q - v / 2) (r := q + 1 / 4) (by linarith) (by linarith)]) j
  apply distinct_of_between hj hk hd hc (α := 1) (β := 1) (by norm_num) (by norm_num) (by norm_num)
  unfold slab
  ring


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
    rw [add_comm (1 / 4) y,add_comm (1 / 4) z] at hs
    have origin := inside_ball hr h₀
    have h₁ := h.face
    have hy := h.hy
    have hz := h.hz
    obtain ⟨i, hi⟩ := missed h.yp
    obtain ⟨j, hj⟩ := missed h.ym
    obtain ⟨k, hk⟩ := missed hp
    obtain ⟨l, hl⟩ := missed hm
    have hij : i ≠ j := by
      rintro rfl
      apply distinct_of_between hi hj (slab_gap hr i (by ring_nf; norm_num)) (origin i)
        zero_le_one zero_le_one (by norm_num)
      unfold slab
      ring
    have hkl : k ≠ l := by
      rintro rfl
      apply distinct_of_between hk hl (slab_gap hr k (by ring_nf; norm_num)) (h₁ k)
        zero_le_one zero_le_one (by norm_num)
      unfold slab
      ring
    rw [← sub_neg_eq_add] at hj hl
    have four : ∀ i j k l : Axis, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l → False :=
      by decide +kernel
    apply four i j k l hij hkl
    · exact mixed hr hy hz hs (by norm_num) (by norm_num) hi hk
    · exact mixed hr hy hz hs (by norm_num) (by norm_num) hi hl
    · exact mixed hr hy hz hs (by norm_num) (by norm_num) hj hk
    · exact mixed hr hy hz hs (by norm_num) (by norm_num) hj hl
  · refine ⟨min y (7/40),0,.inl ⟨?_,rfl⟩,?_⟩
    · rw [abs_of_nonneg (le_min h.hy (by norm_num))]
      exact min_le_right _ _
    · rw [sub_zero,show z - 1 / 2 = z + 1 / 2 - 1 by ring]
      exact chord_hits_207 hr (by linarith only [he]) (by linarith [h.hz])
        (by linarith [h.height])

end

end SquarePacking.CubePacking.Seventeen.FaceTest
