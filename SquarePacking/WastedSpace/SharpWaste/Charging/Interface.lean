module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Overlap
public import SquarePacking.WastedSpace.SharpWaste.Charging.SlabVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite interface sums

One triple per lower tile gives the two exact midpoint
contributions. The same weights are used on both contacts.
The area on the right is unweighted.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

structure Interface (ι : Type*) (η p q : ℝ) where
  indices : Finset ι
  tiles : ι → Triple
  weight : ι → ℝ
  range : ∀ i ∈ indices, weight i ∈ Icc 0 1
  aligned : ∀ i ∈ indices, (tiles i).Aligned η p q
  /-- Upper minus lower for gaps, lower minus upper for intersections. -/
  sign : ℝ
  unit : |sign| = 1
  slopesAt : ∀ i ∈ indices, let T := tiles i
    (p - 4 * η) * |Real.tan T.left.angle - Real.tan T.base.angle| ≤
      2 * (sign * T.mL q) ∧
    (q - 4 * η) * |Real.tan T.right.angle - Real.tan T.base.angle| ≤
      2 * (sign * T.mR p)

namespace Interface

variable {ι : Type*} {η p q : ℝ} (D : Interface ι η p q)

def sum (f : Triple → ℝ) := ∑ i ∈ D.indices, D.weight i * f (D.tiles i)
def lower := D.sum fun T => Real.tan T.base.angle
def upper := D.sum fun T => Real.tan T.right.angle
def shift := D.sum fun T => Real.tan T.left.angle - Real.tan T.right.angle
def drift := D.sum fun T => T.pitchTerm p q
def left := D.sum fun T => D.sign * T.mL q
def right := D.sum fun T => D.sign * T.mR p
def area := ∑ i ∈ D.indices,
  ((p - 4 * η) * (D.sign * (D.tiles i).mL q) + (q - 4 * η) * (D.sign * (D.tiles i).mR p))

theorem balance (one : p + q = 1) :
    2 * (D.left - D.right) = D.sign * (D.lower + D.upper + q * D.shift + 2 * D.drift) := by
  unfold left right lower upper shift drift sum
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  linarith only [congrArg (fun x => D.weight i * D.sign * x) ((D.tiles i).balance one)]

theorem mass :
    0 ≤ D.left ∧ 0 ≤ D.right ∧
      (p - 4 * η) * D.left + (q - 4 * η) * D.right ≤ D.area := by
  have nn (i) (hi : i ∈ D.indices) :
      0 ≤ D.sign * (D.tiles i).mL q ∧ 0 ≤ D.sign * (D.tiles i).mR p := by
    obtain ⟨a,b⟩ := D.slopesAt i hi
    have h := D.aligned i hi
    constructor
    · linarith only [a, mul_nonneg (sub_nonneg.mpr h.lp.le)
        (abs_nonneg (Real.tan (D.tiles i).left.angle - Real.tan (D.tiles i).base.angle))]
    · linarith only [b, mul_nonneg (sub_nonneg.mpr h.lq.le)
        (abs_nonneg (Real.tan (D.tiles i).right.angle - Real.tan (D.tiles i).base.angle))]
  refine ⟨Finset.sum_nonneg (fun i hi => mul_nonneg (D.range i hi).1 (nn i hi).1),
    Finset.sum_nonneg (fun i hi => mul_nonneg (D.range i hi).1 (nn i hi).2), ?_⟩
  unfold left right sum area
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have safe := (D.aligned i hi).segments
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (nn i hi).1 (D.range i hi).2) safe.1.length.le)
    (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (nn i hi).2 (D.range i hi).2) safe.2.length.le)

private theorem weighted_jump {ι : Type*} (I : Finset ι) {f g w : ι → ℝ} {a : ℝ}
    (na : 0 ≤ a) (nw : ∀ i ∈ I, 0 ≤ w i) (le : ∀ i ∈ I, a * |f i| ≤ 2 * g i) :
    a * |∑ i ∈ I, w i * f i| ≤ 2 * ∑ i ∈ I, w i * g i := by
  apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) na).trans
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul, abs_of_nonneg (nw i hi)]
  linarith only [mul_le_mul_of_nonneg_left (le i hi) (nw i hi)]

theorem slopes (hp : 4 * η ≤ p) (hq : 4 * η ≤ q) :
    (p - 4 * η) * |D.upper - D.lower + D.shift| ≤ 2 * D.left ∧
    (q - 4 * η) * |D.upper - D.lower| ≤ 2 * D.right := by
  have nw := fun i hi => (D.range i hi).1
  have eq : D.upper - D.lower + D.shift =
      D.sum (fun T => Real.tan T.left.angle - Real.tan T.base.angle) := by
    unfold upper lower shift sum
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have eq' : D.upper - D.lower =
      D.sum (fun T => Real.tan T.right.angle - Real.tan T.base.angle) := by
    unfold upper lower sum
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [eq, eq']
  exact ⟨weighted_jump D.indices (sub_nonneg.mpr hp) nw
    (fun i hi => (D.slopesAt i hi).1),
    weighted_jump D.indices (sub_nonneg.mpr hq) nw
    (fun i hi => (D.slopesAt i hi).2)⟩

end Interface

end SquarePacking.WastedSpace.SharpWaste.Charging
