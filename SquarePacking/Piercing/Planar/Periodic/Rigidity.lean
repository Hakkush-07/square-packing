module

public import SquarePacking.Piercing.Planar.Frame
public import SquarePacking.Piercing.Planar.Lattice.Cells
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # Rigidity of adjacent unit equilateral triangles

The third vertex lies above or below the midpoint of a fixed unit base
at height √3/2. Distinct third vertices across one edge therefore sum to
the two endpoints. A single ordered triangle determines a frame taking
the standard lattice generators to the two edges at its first vertex.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing.Planar

open HypercubePacking

def unitApart (p q : Point 2) : Prop := (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = 1

variable {x y z w : Point 2}

theorem unitApart.symm (h : unitApart x y) : unitApart y x := by
  unfold unitApart at *
  linarith only [h]

/-- Decompose the third vertex along the unit base and its counterclockwise
perpendicular. The sign of the latter component records the orientation. -/
private theorem coordinates (hxy : unitApart x y) (hxz : unitApart x z) (hyz : unitApart y z) :
    ∃ s : ℝ, s ^ 2 = 3 / 4 ∧
      z 0 = (x 0 + y 0) / 2 - s * (y 1 - x 1) ∧
      z 1 = (x 1 + y 1) / 2 + s * (y 0 - x 0) := by
  have he := hxy.symm
  have hf := hxz.symm
  unfold unitApart at he hf hyz
  let s := (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)
  let d := (y 0 - x 0) * (z 0 - x 0) + (y 1 - x 1) * (z 1 - x 1)
  have hd : d = 1 / 2 := by unfold d; linarith only [he, hf, hyz]
  have h : s ^ 2 + d ^ 2 = 1 := by
    rw [show s ^ 2 + d ^ 2 = ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) *
      ((z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2) by unfold s d; ring, he, hf, one_mul]
  refine ⟨s, by rw [hd] at h; linarith only [h], ?_, ?_⟩
  · unfold d at hd
    unfold s
    linear_combination (y 0 - x 0) * hd - (z 0 - x 0) * he
  · unfold d at hd
    unfold s
    linear_combination (y 1 - x 1) * hd - (z 1 - x 1) * he

theorem unit_reflection (hxy : unitApart x y) (hxz : unitApart x z) (hyz : unitApart y z)
    (hxw : unitApart x w) (hyw : unitApart y w) (ne : w ≠ z) : w = x + y - z := by
  obtain ⟨s, hs, hz₀, hz₁⟩ := coordinates hxy hxz hyz
  obtain ⟨t, ht, hw₀, hw₁⟩ := coordinates hxy hxw hyw
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ht.trans hs.symm) with h | h
  · subst t
    exact (ne (funext (Fin.forall_fin_two.mpr
      ⟨hw₀.trans hz₀.symm, hw₁.trans hz₁.symm⟩))).elim
  · rw [h] at hw₀ hw₁
    apply funext
    rw [Fin.forall_fin_two]
    simp only [Pi.sub_apply, Pi.add_apply]
    constructor <;> linarith only [hw₀, hw₁, hz₀, hz₁]

private def frameOfEdge (a b e : ℝ) (hu : a ^ 2 + b ^ 2 = 1) (he : e ^ 2 = 1) : Frame :=
  .ofColumns a b (e * b) (e * a) hu
    (by rw [mul_pow, mul_pow, he, one_mul, one_mul, add_comm, hu]) (by ring)

theorem lattice_frame (hxy : unitApart x y) (hxz : unitApart x z) (hyz : unitApart y z) :
    ∃ R : Frame, ∀ m n : ℤ, x + m • (y - x) + n • (z - x) =
      x + project R (triangularPoint m n) := by
  obtain ⟨s, hs, hz₀, hz₁⟩ := coordinates hxy hxz hyz
  let e := s / rowSpacing
  have he : e ^ 2 = 1 := by unfold e; rw [div_pow, hs, rowSpacing_sq]; norm_num
  have he' : e * rowSpacing = s := div_mul_cancel₀ _ rowSpacing_pos.ne'
  refine ⟨frameOfEdge (y 0 - x 0) (y 1 - x 1) e hxy.symm he, ?_⟩
  intro m n
  funext i
  simp only [Pi.add_apply, zsmul_eq_mul]
  fin_cases i
  · change x 0 + m * (y 0 - x 0) + n * (z 0 - x 0) = x 0 +
      ((y 0 - x 0) * (m + (n : ℝ) / 2) - e * (y 1 - x 1) * (n * rowSpacing))
    rw [hz₀, ← he']
    ring
  · change x 1 + m * (y 1 - x 1) + n * (z 1 - x 1) = x 1 +
      ((y 1 - x 1) * (m + (n : ℝ) / 2) + e * (y 0 - x 0) * (n * rowSpacing))
    rw [hz₁, ← he']
    ring

end SquarePacking.Piercing.Planar
