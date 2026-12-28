module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Jumps
public import SquarePacking.WastedSpace.SharpWaste.Charging.Shares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Contact selection in the unused normal direction
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

/-- No section cuts are needed on the reserved test region. Z is in
section coordinates for d. There are no sites in the other direction. -/
def testWindows (d : TransportDirection) (Z : Set Point) : Windows Unit where
  region e _ := {p ∈ Z | e = d}
  centers _ _ := ∅
  unique _ _ _ _ _ _ := Subsingleton.elim ..

variable {ι : Type*} {tile : ι → UnitSquare} {d : TransportDirection}
    {p : Point} {x ρ η τ κ : ℝ} {i j : ι}

/-- Both centres are within 1/2-ρ of the same abscissa. Their common
trimmed interval about the midpoint therefore has length at least ρ.
There is no near-alignment requirement on the transverse positions. -/
theorem short_visible (N : NormalLine tile d p ρ η x) (hx : x ∈ side p.1)
    {Z : Set Point} (pz : p ∈ Z)
    (hi : touch tile d p x i) (hj : touch tile d p x j) (lt : level tile d i < level tile d j)
    (pitch : |level tile d j - level tile d i - 1| ≤ η / 16) :
    Visible (testWindows d Z) tile (1 - ρ - 4 * η) η (Contact.mk d i j) := by
  have a := N.core i hi
  have b := N.core j hj
  have near : |p.1 - transverse tile d 1 i| ≤ 1 :=
    abs_le.mpr (by constructor <;> linarith [abs_le.mp a,hx.1,hx.2,N.pos,N.trim])
  have yy := (N.ordered hi hj lt).2.1
  refine ⟨⟨(),d.physical p,?_,?_,?_⟩,⟨by change i ≠ j; rintro rfl; exact lt.ne rfl, ?_, ?_⟩⟩
  · simp only [Contact.nearFace,Contact.low,LinearIsometryEquiv.symm_apply_apply,
      transverse_center,level_center]
    exact ⟨near,yy⟩
  · simpa [testWindows] using pz
  · simp [testWindows,outside]
  · linarith [N.trim,N.pos]
  intro y hy
  simp only [band,mem_Icc,Contact.midpoint,Contact.low,Contact.high,transverse_center] at hy
  refine ⟨N.pos,N.small.trans (by norm_num),(d.abs_sectionTile_angle _).trans_le (N.tilt i hi),
    (d.abs_sectionTile_angle _).trans_le (N.tilt j hj),?_,?_,?_⟩
  · simpa only [Contact.low,Contact.high,level_center] using pitch
  all_goals
    simp only [Contact.low,Contact.high,transverse_center]
    apply abs_le.mpr
    constructor <;> linarith only [hy.1,hy.2,abs_le.mp a,abs_le.mp b,N.trim,N.pos]

/-- Construct one finite family covering every test site, even if the
set is chosen after the main allocation. -/
theorem test_family (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (Z : Set Point) (d : TransportDirection) {R : ℝ} (bd : ∀ p ∈ Z, ‖p‖ ≤ R)
    (tilt : ∀ p ∈ Z, ∀ x ∈ side p.1, ∀ i, touch tile d p x i → (tile i).inclination ≤ η / 64)
    (ρ : ℝ) :
    ∃ F : Family tile η, (∀ k ∈ F.keys, SmoothUse (testWindows d Z) tile k) ∧
      (∀ k ∈ F.keys, ρ ≤ F.width k) ∧ ∀ p ∈ Z, Covered F d p ρ := by
  obtain ⟨F,h⟩ := visible_family hd (testWindows d Z) (R := R)
    (fun _ _ p e => bd p e.1) (1 - ρ - 4 * η) η
  refine ⟨F,h.smooth,fun k hk => by linarith [h.long k hk],fun p hp => ⟨tilt p hp,?_⟩⟩
  intro x hx N i j hi hj lt pitch
  exact h.all _ (short_visible N hx hp hi hj lt pitch)

end SquarePacking.WastedSpace.SharpWaste.Gap
