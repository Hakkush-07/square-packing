module

public import SquarePacking.CubePacking.Seventeen.FaceTest.Basic
public import SquarePacking.CubePacking.Seventeen.FaceTest.Centre

/-! # Finding a segment with a unit chord -/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.FaceTest

open TwentyTwo Transverse

noncomputable section
open Nineteen Patch

variable {R : Mat} {x y z : ℝ}

/-- A single face mark and no shifts imply this upper bound on both
transverse coordinates. -/
theorem middle (go : ∀ i, Good R i) (o : Ordered R x y z) (miss : ¬ShiftHit R x y z) :
    y < 1 / 2 := by
  by_contra! hy
  have hz : z ≤ 1 / 2 := le_of_not_gt fun he => miss (o.high he.le)
  have hy' : y ≤ 3 / 5 := le_of_not_gt fun he => miss (o.far he.le hz)
  have hv : |y - 3 / 5| ≤ 1 / 10 := by rw [abs_le]; constructor <;> linarith
  have hw := (margin_bounds o.frame 0).2
  have hu : |x - 3 / 5| ≤ 2 / 5 := by
    rw [abs_le]
    constructor <;> linarith only [hy,o.yx,o.wallX,hw]
  rcases le_total x (3 / 5) with h | h
  · apply miss
    apply o.chord hz
    linarith only [sq_within (x := x - 3 / 5) (r := 1 / 10)
      (by linarith only [hy,o.yx]) (by linarith), sq_within (abs_le.mp hv).1 (abs_le.mp hv).2]
  have hl : |x - 3 / 5| ≤ margin R 0 - 1 / 10 := by
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [o.wallX]
  have hc : Inside R (x-3/5) (y-3/5) 0 := inside_ball o.frame (by
    linarith only [sq_within (abs_le.mp hu).1 (abs_le.mp hu).2,
      sq_within (abs_le.mp hv).1 (abs_le.mp hv).2])
  have hh := chord o.frame hc (fun i => (go i).narrow hu hl hv)
    (t := z + 1 / 2) (by linarith [o.pos]) (by linarith)
  rw [show z + 1 / 2 - 1 = z - 1 / 2 by ring] at hh
  exact miss hh.symm

theorem paired (go : ∀ i, Good R i) (h : Data R x y z)
    (hx : 2 / 5 ≤ x) (hy : y ≤ 1 / 2) : Hit R x y z := by
  let p := min y (93 / 500)
  have hp : |p| ≤ 93 / 500 := by
    rw [abs_of_nonneg (le_min h.hy (by norm_num))]
    exact min_le_right _ _
  have hu : |x - 3 / 5| ≤ 2 / 5 := by
    rw [abs_le]
    constructor <;> linarith only [hx,h.wall,(margin_bounds h.frame 0).2]
  have choice : |x - 3 / 5| ≤ margin R 0 - 1 / 10 ∨ |x - 3 / 5| ≤ 1 / 5 := by
    rcases le_total (3 / 5) x with a | a
    · left
      rw [abs_of_nonneg (sub_nonneg.mpr a)]
      linarith only [h.wall]
    · right
      rw [abs_le]
      constructor <;> linarith
  have at_zero {v : ℝ} (hv : |v| ≤ 207 / 500) : Inside R (x-3/5) v 0 := by
    rcases choice with h₁ | h₁
    · apply inside_disk_437 h.frame (h₁.trans (le_max_right _ _))
      linarith only [sq_within (abs_le.mp hv).1 (abs_le.mp hv).2]
    · apply inside_ball h.frame
      linarith only [sq_within (abs_le.mp hv).1 (abs_le.mp hv).2,
        sq_within (abs_le.mp h₁).1 (abs_le.mp h₁).2]
  have hit {v : ℝ} (hv : |v| ≤ 207 / 500) (hb : ∀ i, Safe R (x-3/5) v i) :
      Inside R (x-3/5) v (z+1/2) ∨ Inside R (x-3/5) v (z-1/2) := by
    rw [show z - 1 / 2 = z + 1 / 2 - 1 by ring]
    exact chord h.frame (at_zero hv) hb (by linarith [h.hz]) (by linarith [h.height])
  refine ⟨p,1 / 10,.inr ⟨hp,rfl⟩,?_⟩
  rw [show x - 1 / 2 - 1 / 10 = x - 3 / 5 by ring]
  rcases le_total y (93 / 500) with hh | hh
  · rw [show p = y from min_eq_left hh,sub_self]
    rcases choice with h₁ | h₁
    · exact hit (by norm_num) (fun i => (go i).narrow hu h₁ (by norm_num))
    rw [show z - 1 / 2 = z + 1 / 2 - 1 by ring]
    exact chord_hits_207 h.frame
      (by linarith only [sq_within (abs_le.mp h₁).1 (abs_le.mp h₁).2])
      (by linarith [h.hz]) (by linarith [h.height])
  have he : p = 93 / 500 := min_eq_right hh
  have hv : y-p ∈ Set.Icc (0 : ℝ) (207 / 500) := by constructor <;> linarith
  have miss : ¬ ∀ i, Safe R (x-3/5) (y-p-207/500) i := by
    intro all
    have hp' := hit (v := y-p-207/500) (by rw [abs_le]; constructor <;> linarith) all
    rw [show y-p-207/500 = y-3/5 by rw [he]; ring] at hp'
    exact h.shift hp'.symm
  obtain ⟨i,hi⟩ := not_forall.mp miss
  exact hit (by rw [abs_of_nonneg hv.1]; exact hv.2) ((go i).both hu choice hv hi)

end

end SquarePacking.CubePacking.Seventeen.FaceTest
