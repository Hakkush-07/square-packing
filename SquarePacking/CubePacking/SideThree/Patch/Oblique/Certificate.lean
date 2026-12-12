module

public import SquarePacking.CubePacking.SideThree.Patch.Oblique.Check
public import SquarePacking.CubePacking.SideThree.Patch.Oblique.Polynomial

/-! # Conditional oblique inequalities

Each sign pair shares its formulas between real geometry and integer
coefficient arithmetic. The external runner evaluates the five finite
checks. Lean proves their interpretation at every point of the unit cube.
-/

-- The external check is an explicit hypothesis with no global instance.
set_option linter.concreteInstances false

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.Patch.Oblique

open Poly

/-- The external coefficient and bisection check. No instance is supplied. -/
class Certificate : Prop where
  checked : check = true

private theorem checks_ok [Certificate] :
    positiveInput.check (forward true) = true ∧
    negativeInput.check (forward false) = true ∧
    orderedInput.check backward = true ∧
    plusInput.check (extra 1) = true ∧
    minusInput.check (extra (-1)) = true := by
  simpa only [check, Bool.and_eq_true] using Certificate.checked

section
variable {x y z : ℝ}
variable (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
  (hz : z ∈ Set.Icc (0 : ℝ) 1)

include hx hy hz in
private theorem signs_of_check {s : Input} {f : Poly → Poly → Poly → Poly → Poly}
    (h : s.check f = true) :
    0 ≤ value x y z (f (-1) X Y Z) ∨ 0 ≤ value x y z (f 1 X Y Z) := by
  simp only [Input.check, Bool.and_eq_true] at h
  rw [← matchesTable_sound x y z h.1, ← matchesTable_sound x y z h.2.1,
    value_expand, value_expand]
  exact s.subdivision.sound h.2.2 x hx y hy z hz

end

private theorem forward_value (x y z : ℝ) (e : Bool) (j : Poly) :
    value x y z (forward e j X Y Z) = forward e (value x y z j) x y z := by
  cases e <;> simp [forward, cosine, sine, denom,
    value_nat x y z 2, value_nat x y z 11, value_nat x y z 20, value_nat x y z 31]

private theorem backward_value (x y z : ℝ) (j : Poly) :
    value x y z (backward j X Y Z) = backward (value x y z j) x y z := by
  simp [backward, cosine, sine, denom,
    value_nat x y z 2, value_nat x y z 11, value_nat x y z 20, value_nat x y z 31,
    value_nat x y z 40]

private theorem extra_value (x y z : ℝ) (i j : Poly) :
    value x y z (extra i j X Y Z) = extra (value x y z i) (value x y z j) x y z := by
  simp [extra, cosine, sine, denom,
    value_nat x y z 2, value_nat x y z 5, value_nat x y z 8, value_nat x y z 20,
    value_nat x y z 50, value_nat x y z 83]

variable [Certificate] (x y z : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
  (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1)
include hx hy hz

theorem positive : 0 ≤ forward true (-1) x y z ∨ 0 ≤ forward true 1 x y z := by
  simpa only [forward_value, value_one, value_neg] using signs_of_check hx hy hz checks_ok.1

theorem negative : 0 ≤ forward false (-1) x y z ∨ 0 ≤ forward false 1 x y z := by
  simpa only [forward_value, value_one, value_neg] using signs_of_check hx hy hz checks_ok.2.1

theorem ordered : 0 ≤ backward (-1) x y z ∨ 0 ≤ backward 1 x y z := by
  simpa only [backward_value, value_one, value_neg] using signs_of_check hx hy hz checks_ok.2.2.1

theorem plus : 0 ≤ extra 1 (-1) x y z ∨ 0 ≤ extra 1 1 x y z := by
  simpa only [extra_value, value_one, value_neg] using signs_of_check hx hy hz checks_ok.2.2.2.1

theorem minus : 0 ≤ extra (-1) (-1) x y z ∨ 0 ≤ extra (-1) 1 x y z := by
  simpa only [extra_value, value_one, value_neg] using signs_of_check hx hy hz checks_ok.2.2.2.2

end SquarePacking.CubePacking.Seventeen.Patch.Oblique
