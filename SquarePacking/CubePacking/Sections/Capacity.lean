module

public import SquarePacking.CubePacking.Sections.Basic
import Mathlib.Algebra.BigOperators.Pi

/-! # Inscribing a planar unit square in a horizontal cube section -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.CubePacking

/-- A linear functional on a centered coordinate box attains every value between its
opposite supporting values, including when the box or the functional is degenerate. -/
theorem exists_box_point_of_abs_le {γ r : Point3} {z : ℝ} (hr : ∀ j, 0 ≤ r j)
    (hz : |z| ≤ ∑ j, |γ j| * r j) :
    ∃ p : Point3, (∀ j, |p j| ≤ r j) ∧ ∑ j, γ j * p j = z := by
  let R := ∑ j, |γ j| * r j
  by_cases hR : R = 0
  · have hz' : z = 0 := abs_nonpos_iff.mp (hz.trans_eq hR)
    exact ⟨0, by simpa using hr, by simp [hz']⟩
  have hpos : 0 < R := lt_of_le_of_ne
    (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hr j)) (Ne.symm hR)
  let v (j : Fin 3) := if 0 ≤ γ j then r j else -r j
  have habs j : |v j| = r j := by
    dsimp [v]; split_ifs <;> simp [abs_of_nonneg (hr j)]
  have hdot j : γ j * v j = |γ j| * r j := by
    dsimp [v]; split_ifs with h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  refine ⟨fun j => z / R * v j, fun j => ?_, ?_⟩
  · rw [abs_mul, abs_div, habs, abs_of_pos hpos]
    exact (mul_le_mul_of_nonneg_right ((div_le_one hpos).mpr hz) (hr j)).trans_eq (one_mul _)
  · simp_rw [show ∀ j, γ j * (z / R * v j) = z / R * (γ j * v j) from fun j => by ring,
      hdot, ← Finset.mul_sum]
    exact div_mul_cancel₀ _ hR

/-- The signed vertical components of the three intrinsic coordinate axes. -/
def UnitCube.verticalRow (q : UnitCube) (j : Fin 3) : ℝ := q.frame.symm (Pi.single j 1) 2

theorem UnitCube.height_displacement (q : UnitCube) (u : Point3) :
    q.frame.symm u 2 = ∑ j, q.verticalRow j * u j := by
  conv_lhs => rw [pi_eq_sum_univ' u, map_sum]
  simp [UnitCube.verticalRow, Finset.sum_apply, mul_comm]

/-- The physical unit vectors in the directions of the two sides of a planar tile. -/
def horizontalU (θ : ℝ) : Point3 := ![Real.cos θ, Real.sin θ, 0]
def horizontalV (θ : ℝ) : Point3 := ![-Real.sin θ, Real.cos θ, 0]

/-- Width of a horizontal unit square, measured along each intrinsic cube coordinate. -/
def UnitCube.squareWidth (q : UnitCube) (θ : ℝ) (j : Fin 3) : ℝ :=
  |q.frame (horizontalU θ) j| + |q.frame (horizontalV θ) j|

/-- Formula (12). An admissible capacity produces an actual planar tile in the section,
with the prescribed real rotation angle. -/
theorem UnitCube.containsSquareAt_of_capacity (q : UnitCube) (θ z : ℝ)
    (hw : ∀ j, q.squareWidth θ j ≤ 1)
    (hz : 2 * |z - q.center 2| ≤ ∑ j, |q.verticalRow j| * (1 - q.squareWidth θ j)) :
    q.containsSquareAt z := by
  let r (j : Fin 3) := (1 - q.squareWidth θ j) / 2
  have hcap : |z - q.center 2| ≤ ∑ j, |q.verticalRow j| * r j := by
    dsimp [r]
    simp only [← mul_div_assoc, ← Finset.sum_div]
    linarith
  obtain ⟨p, hp, he⟩ := exists_box_point_of_abs_le (fun j => by dsimp [r]; linarith [hw j]) hcap
  let c := q.center + q.frame.symm p
  have hc : c 2 = z := by
    change q.center 2 + q.frame.symm p 2 = z
    rw [q.height_displacement, he]; ring
  let t : UnitSquare := ⟨(c 0, c 1), θ⟩
  refine ⟨t, fun x hx => ?_⟩
  obtain ⟨hu, hv⟩ := hx
  let u := (t.coord x).1
  let v := (t.coord x).2
  have hpoint : atHeight z x = c + u • horizontalU θ + v • horizontalV θ := by
    have hx' := t.verticalLine_coord x
    have h₀ := congrArg Prod.fst hx'
    have h₁ := congrArg Prod.snd hx'
    ext j
    fin_cases j
    · change x.1 = c 0 + u * Real.cos θ + v * -Real.sin θ
      change c 0 + u * Real.cos θ - v * Real.sin θ = x.1 at h₀
      linarith
    · change x.2 = c 1 + u * Real.sin θ + v * Real.cos θ
      exact h₁.symm
    · change z = c 2 + u * 0 + v * 0
      simpa using hc.symm
  change atHeight z x ∈ q.closedTile
  apply UnitCube.mem_closedTile.mpr
  intro j
  have hcoord : q.coord (atHeight z x) =
      p + u • q.frame (horizontalU θ) + v • q.frame (horizontalV θ) := by
    rw [UnitCube.coord, hpoint]
    dsimp only [c]
    rw [show q.center + q.frame.symm p + u • horizontalU θ + v • horizontalV θ - q.center =
      q.frame.symm p + u • horizontalU θ + v • horizontalV θ by abel]
    simp
  rw [hcoord]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hu' : |u| ≤ 1 / 2 := abs_le.mpr hu
  have hv' : |v| ≤ 1 / 2 := abs_le.mpr hv
  calc
    _ ≤ |p j| + |u * q.frame (horizontalU θ) j| + |v * q.frame (horizontalV θ) j| :=
      (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ r j + (1 / 2) * |q.frame (horizontalU θ) j| + (1 / 2) * |q.frame (horizontalV θ) j| := by
      simp only [abs_mul]
      gcongr
      exact hp j
    _ = 1 / 2 := by dsimp [r, squareWidth]; ring

end SquarePacking.CubePacking
