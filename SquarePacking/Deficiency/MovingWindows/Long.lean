module

public import SquarePacking.Deficiency.MovingWindows.Smooth
public import SquarePacking.WastedSpace.SharpWaste.Charging.VariationSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The three ranges of a long profile

Split at the upper cutoff first and then at the lower cutoff. This
is exact for variation even without a regularity assumption. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.MovingWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}

def longProfile (Q : Tube tile δ) (R : Work) :=
  profile R.centers (fun t => |Q.mean t|) id Q.M Q.floor

def bands (Q : Tube tile δ) (R : Work) (ν μ : ℝ) :=
  let p := longProfile Q R
  let V := fun f => variation Q.M f R.first R.last
  V (fun t => min (p t) ν) + V (fun t => cut ν (min (p t) μ)) + V (fun t => cut μ (p t))

theorem bands_eq (Q : Tube tile δ) (R : Work) {ν μ : ℝ} (h : ν ≤ μ) :
    bands Q R ν μ = total Q R (fun _ => 0) := by
  have eq := variation_split (fun t => min (longProfile Q R t) μ) ν (Icc R.first R.last)
  simp only [min_assoc, min_eq_right h] at eq
  have id : difference Q.mean (fun _ => 0) = fun t => |Q.mean t| := by
    funext t
    rw [difference, sub_zero]
  unfold bands
  simp only [variation, ← mul_add, eq, variation_split]
  rw [total, id]
  rfl

theorem reference_zero (Q : Tube tile δ) (R : Work) :
    reference Q R (fun _ => 0) = 0 := by
  have h : eVariationOn (fun _ : ℝ => (0 : ℝ)) (Icc R.first R.last) = 0 := by
    apply eVariationOn.constant_on
    rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩
    rfl
  rw [reference, variation, h, mul_zero]

end SquarePacking.Deficiency.MovingWindows
