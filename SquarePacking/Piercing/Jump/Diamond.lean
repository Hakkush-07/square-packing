module

public import SquarePacking.HypercubePacking.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A diamond in two selected directions of a unit cube

The test cube has a square turned by 45 degrees in one coordinate plane.
The remaining coordinates run independently over unit intervals.
-/

public section
noncomputable section

open Finset

namespace SquarePacking.Piercing.Jump

open HypercubePacking

variable {d : ℕ} {x y : Fin d}

@[expose] def radius : ℝ := 1 / Real.sqrt 2

theorem radius_pos : 0 < radius := by unfold radius; positivity

theorem radius_sq : radius ^ 2 = 1 / 2 := by
  rw [radius, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_pow]

theorem twice_radius : 2 * radius = Real.sqrt 2 := by
  rw [radius, ← mul_div_assoc, div_eq_iff (by positivity)]
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem radius_le_one : radius ≤ 1 := by
  apply (sq_le_sq₀ radius_pos.le zero_le_one).mp
  rw [radius_sq]
  norm_num

private def component (x y : Fin d) (p : Point d) (i : Fin d) :=
  if i = x then radius * (p x + p y)
  else if i = y then radius * (p x - p y)
  else p i

private theorem split (ne : x ≠ y) (f : Fin d → ℝ) :
    ∑ i, f i = f x + f y + ∑ i ∈ (univ.erase x).erase y, f i := by
  rw [add_assoc, add_sum_erase _ _ (mem_erase.mpr ⟨ne.symm, mem_univ _⟩),
    add_sum_erase _ _ (mem_univ _)]

private def turn (ne : x ≠ y) : Euclidean d ≃ₗᵢ[ℝ] Euclidean d :=
  LinearIsometry.toLinearIsometryEquiv
    ({ toFun := fun p => WithLp.toLp 2 (component x y p.ofLp)
       map_add' := by
         intro p q
         ext i
         simp only [component, PiLp.add_apply]
         split_ifs <;> ring
       map_smul' := by
         intro a p
         ext i
         simp [component]
         split_ifs <;> ring
       norm_map' := by
         intro p
         apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
         simp only [EuclideanSpace.real_norm_sq_eq]
         change (∑ i, component x y p.ofLp i ^ 2) = ∑ i, p i ^ 2
         rw [split ne, split ne (fun i => p i ^ 2)]
         congr 1
         · simp only [component, ne.symm, ↓reduceIte, mul_pow, radius_sq]
           ring
         · apply sum_congr rfl
           intro i hi
           obtain ⟨hy, hx⟩ := mem_erase.mp hi
           simp [component, hy, (mem_erase.mp hx).1]
    } : Euclidean d →ₗᵢ[ℝ] Euclidean d) rfl

def diamond (ne : x ≠ y) (c : Point d) : UnitCube d := ⟨c, (turn ne).symm⟩

theorem diamond_bounds (ne : x ≠ y) {p c : Point d} (hp : p ∈ (diamond ne c).closedTile) :
    |p x - c x| + |p y - c y| ≤ radius ∧
    ∀ i, i ≠ x → i ≠ y → |p i - c i| ≤ 1 / 2 := by
  have h (i) : |component x y (p - c) i| ≤ 1 / 2 := UnitCube.mem_closedTile.mp hp i
  have scale (t : ℝ) (ht : |radius * t| ≤ 1 / 2) : |t| ≤ radius := by
    rw [abs_mul, abs_of_pos radius_pos] at ht
    apply (mul_le_mul_iff_right₀ radius_pos).mp
    rwa [← sq, radius_sq]
  constructor
  · have ha := h x
    have hb := h y
    simp only [component, ne.symm, ↓reduceIte, Pi.sub_apply] at ha hb
    obtain ⟨ha₁, ha₂⟩ := abs_le.mp (scale _ ha)
    obtain ⟨hb₁, hb₂⟩ := abs_le.mp (scale _ hb)
    rw [abs_eq_max_neg, abs_eq_max_neg]
    simp only [max_def]
    split_ifs <;> linarith
  · intro i hi hj
    simpa [component, hi, hj] using h i

end SquarePacking.Piercing.Jump
