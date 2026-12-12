module

public import SquarePacking.CubePacking.Seventeen.FaceTest.Basic
public import SquarePacking.CubePacking.Seventeen.FaceTest.Cases

/-! # The simultaneous chord test in an arbitrary orthogonal frame -/

@[expose] public section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen.FaceTest

variable [FaceTest.Cover]

open TwentyTwo Transverse

noncomputable section
open Nineteen Patch

variable {R : Mat}

theorem normal_good (hr : IsFrame R) (r : Rotation) (e : Bool) (hs : 0 < r.s)
    (rows : Rows R r e) : Good R 2 := by
  obtain ⟨a,_,_,b,_,_,c,d,f⟩ := r.rows
  have z₀ : R 2 2 = r.c := (rows.z 0).trans c
  have z₁ : R 2 0 = r.s * r.U := (rows.z 1).trans d
  have z₂ : R 2 1 = r.s * r.W := (rows.z 2).trans f
  have p := mul_nonneg hs.le r.uw.left
  have q := mul_nonneg hs.le r.uw.right
  have sl : slack R 2 = r.s * r.gap := by
    rw [slack_eq hr (j := 0) (k := 1) (by decide) (by decide) (by decide),
      z₁,z₂,abs_of_nonneg p,abs_of_nonneg q,Rotation.gap]
    ring
  have eq (u v : ℝ) : Safe R u v 2 ↔ |r.B * (signOf e * u) - r.A * v| ≤ r.gap := by
    rw [Safe,sl,show R 0 2 = r.s * r.A from (rows.x 0).trans a,
      show R 1 2 = signOf e * (r.s * r.B) from (rows.y 0).trans (by rw [b])]
    rw [show signOf e * (r.s * r.B) * u - r.s * r.A * v =
      r.s * (r.B * (signOf e * u) - r.A * v) by ring, abs_mul, abs_of_pos hs]
    exact mul_le_mul_iff_right₀ hs
  have m : margin R 0 - 1 / 10 = limit r := by
    have he : width R 0 = |R 0 (order 0)| + |R 0 (order 1)| + |R 0 (order 2)| :=
      sum_three (by decide) (by decide) (by decide)
    rw [margin,he,rows.x,rows.x,rows.x,limit]
    ring
  have av (u : ℝ) : |signOf e * u| = |u| := by cases e <;> simp [signOf]
  have a₀ := r.ab.left
  have b₀ := r.ab.right
  constructor
  · intro u v hu hw hv
    rw [m] at hw
    rw [eq]
    have h := abs_sub (r.B * (signOf e * u)) (r.A * v)
    rw [abs_mul,av,abs_mul,abs_of_nonneg a₀,abs_of_nonneg b₀] at h
    linarith only [h, base r hu hw,mul_le_mul_of_nonneg_left hv a₀]
  intro u v hu hw hv hf j
  rw [m] at hw
  rw [eq,not_le] at hf
  have cap : |r.B * (signOf e * u)| ≤ r.gap := by
    rw [abs_mul,abs_of_nonneg b₀,av]
    rcases hw with hw | hw
    · linarith only [base r hu hw,a₀]
    · linarith only [rotation_gap r,mul_le_mul_of_nonneg_left hw b₀,r.ab.right_le]
  have h₁ : r.gap < r.B * (signOf e * u) + r.A * (207 / 500 - v) := by
    rcases lt_abs.mp hf with hh | hh
    · linarith only [hh]
    · linarith only [hh,(abs_le.mp cap).1,mul_le_mul_of_nonneg_left hv.2 a₀]
  have all := pair r (u := signOf e * u) (by rwa [av]) (by rwa [av]) hv h₁
  have atCol (j : Axis) : Safe R u v (order j) ↔
      |r.y j * (signOf e * u) - r.x j * v| ≤ slack R (order j) := by
    rw [Safe,rows.x,rows.y,mul_right_comm, mul_comm (signOf e * u)]
  fin_cases j
  · have h : slack R 0 = gap r true := by
      rw [slack_eq hr (j := 2) (k := 1) (by decide) (by decide) (by decide),z₀,z₂,
        abs_of_nonneg r.cs.left,abs_of_nonneg q]
      simp only [gap,↓reduceIte]
      ring
    exact (atCol 1).mpr ((all true).trans_eq h.symm)
  · have h : slack R 1 = gap r false := by
      rw [slack_eq hr (j := 2) (k := 0) (by decide) (by decide) (by decide),z₀,z₁,
        abs_of_nonneg r.cs.left,abs_of_nonneg p]
      simp only [gap,Bool.false_eq_true,↓reduceIte]
      ring
    exact (atCol 2).mpr ((all false).trans_eq h.symm)
  · change Safe R u v 2
    rw [eq,abs_le]
    have hv₀ := mul_nonneg a₀ hv.1
    constructor
    · linarith only [rotation_gap r, r.ab.left_le,h₁]
    · linarith only [(abs_le.mp cap).2,hv₀]

theorem good (hr : IsFrame R) (i : Axis) : Good R i := of_normal normal_good hr i

end

end SquarePacking.CubePacking.Seventeen.FaceTest
