module

public import SquarePacking.WastedSpace.SharpWaste.Spans.MaterialLoss
public import SquarePacking.WastedSpace.SharpWaste.Spans.ShortSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparison on arbitrary and eligible sections

Use one pointwise error for the transverse average and the interpolation.
The lower estimate on eligible sections also pays for the change of slope
from the chosen anchor and for the floor.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

variable {ι : Type} {tile : ι → UnitSquare} {δ ρ η κ B H C : ℝ}
    {Q : Tube tile δ} {R : Work}

theorem section_reading (tile : ι → UnitSquare) (δ : ℝ) (d : TransportDirection) (z : Point) :
    sectionAngle tile δ d z = reading tile δ d z := by
  cases d <;> simp [reading,sectionAngle,TransportDirection.sign,TransportDirection.physical]

theorem trace_magnitude {n : ℕ} {L U e α : ℝ} {z : Point}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    (fit : TraceFit P d δ U α e z) :
    |magnitude P.pinwheelCompletion δ d z - abs (reading P.pinwheelCompletion δ d z)| ≤
      2 * α * e := by
  have a := fit.1
  change |‖capField (sectionBoard P d).pinwheelCompletion δ (coords L d z)‖ -
    abs (signedField (sectionBoard P d).pinwheelCompletion δ (coords L d z))| ≤ _ at a
  have re := congrArg Complex.re (coords_cap P d δ z)
  change signedField (sectionBoard P d).pinwheelCompletion δ (coords L d z) =
    signedField P.pinwheelCompletion δ (d.physical z) at re
  rw [coords_cap,re] at a
  cases d
  · exact a
  rw [reading,abs_neg]
  exact a

variable {K : ℝ}

theorem patch_value (R : Work)
    (eq : Q.transform = compareAt K Q.slope (Q.floor / Q.M)) (t : ℝ) :
    |Q.value R t - comparison K Q.slope (Q.floor / Q.M) (Q.discrepancy t)| ≤
      patchError Q R t := by
  rw [Tube.value_comparison eq]
  exact comparison_lipschitz ..

theorem comparison_above (basic : Q.Basic)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (grad : ∀ p,
      ‖fderiv ℝ (sectionAngle tile δ Q.d) p‖ ≤ gradDensity tile Q.d C p)
    (R : Work) (eq : Q.transform = compareAt K Q.slope (Q.floor / Q.M))
    {z : Point} (ht : z.2 ∈ Icc Q.l Q.r) (inside : z.1 ∈ closedStrip Q z.2) :
    Q.value R z.2 ≤ magnitude tile δ Q.d z + profileError Q R C z.2 := by
  have patch := (le_abs_self _).trans (patch_value R eq z.2)
  have avg := (abs_sub_abs_le_abs_sub ..).trans (mean_error basic hd hp grad ht inside)
  have size : |sectionAngle tile δ Q.d z| ≤ magnitude tile δ Q.d z := by
    rw [sectionAngle,abs_mul,show |-Q.d.sign| = 1 by
      cases Q.d <;> norm_num [TransportDirection.sign],one_mul]
    exact Complex.abs_re_le_norm (capField tile δ _)
  unfold Tube.discrepancy at patch
  unfold profileError
  linarith only [patch,avg,size,comparison_upper K Q.slope (Q.floor / Q.M) (Q.mean z.2)]

theorem comparison_below (basic : Q.Basic)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (grad : ∀ p,
      ‖fderiv ℝ (sectionAngle tile δ Q.d) p‖ ≤ gradDensity tile Q.d C p)
    (R : Work) (eq : Q.transform = compareAt K Q.slope (Q.floor / Q.M))
    {z : Point} (ht : z.2 ∈ Icc Q.l Q.r) (inside : z.1 ∈ closedStrip Q z.2)
    (cap : magnitude tile δ Q.d z ≤ K) {a b : ℝ}
    (trace : |magnitude tile δ Q.d z - abs (reading tile δ Q.d z)| ≤ a)
    (drift : |Q.slope - reading tile δ Q.d z| ≤ b) :
    magnitude tile δ Q.d z ≤ Q.value R z.2 + profileError Q R C z.2 +
      (a + 2 * b + Q.floor / Q.M) := by
  have patch := (neg_le_abs _).trans (patch_value R eq z.2)
  have mean := mean_error basic hd hp grad ht inside
  rw [section_reading] at mean
  have shift := (abs_abs_sub_abs_le_abs_sub ..).trans drift
  have gap := abs_sub_le (magnitude tile δ Q.d z) |reading tile δ Q.d z| |Q.slope|
  rw [abs_sub_comm |reading tile δ Q.d z|] at gap
  have gap' := abs_sub_le (Q.mean z.2) (reading tile δ Q.d z) Q.slope
  rw [abs_sub_comm (reading tile δ Q.d z) Q.slope] at gap'
  have v := comparison_lower (s := Q.slope) (L := Q.mean z.2)
    (div_nonneg basic.floor basic.weight.pos.le) cap
  unfold Tube.discrepancy at patch
  unfold profileError
  linarith only [patch,mean,trace,drift,shift,gap,gap',v]

end SquarePacking.WastedSpace.SharpWaste.Spans
