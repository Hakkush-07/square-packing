module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Visible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Long contacts seen from a smooth part of a window

The same margin which suppresses lateral errors also excludes the
short-overlap alternative in the seed test.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {tile : ι → UnitSquare} {d : TransportDirection}
    {p : Point} {x y ρ η : ℝ} {i j : ι} {δ M U e c a b : ℝ} {G : Family tile η}
    {α : Type*} {W : Windows α} {z : α}

structure Active (W : Windows α) (tile : ι → UnitSquare) (d : TransportDirection)
    (p : Point) (ρ η : ℝ) : Prop where
  site : ∃ z, p ∈ W.region d z ∧ outside (W.centers d z) p.2
  tilt : ∀ x ∈ side p.1, ∀ i, touch tile d p x i → (tile i).inclination ≤ η / 64
  extreme : ∀ i j, |p.1 - transverse tile d 1 i| ≤ 1 →
    |p.2 - level tile d i - 1 / 2| ≤ 3 / 200 →
    |level tile d j - level tile d i - 1| ≤ 1 / 100 →
    |transverse tile d 1 j - transverse tile d 1 i| < ρ ∨
      1 - ρ < |transverse tile d 1 j - transverse tile d 1 i|

theorem NormalLine.visible {τ κ : ℝ} (C : Accuracy τ ρ η κ)
    (N : NormalLine tile d p ρ η x) (hx : x ∈ side p.1)
    (S : Active W tile d p ρ η)
    (hi : touch tile d p x i) (hj : touch tile d p x j) (lt : level tile d i < level tile d j)
    (pitch : |level tile d j - level tile d i - 1| ≤ η / 16) :
    Visible W tile ρ η (Contact.mk d i j) := by
  have a := N.core i hi
  have b := N.core j hj
  have pr := C.split
  have near : |p.1 - transverse tile d 1 i| ≤ 1 :=
    abs_le.mpr (by constructor <;> linarith [abs_le.mp a,hx.1,hx.2])
  have yy := (N.ordered hi hj lt).2.1
  have short := S.extreme i j near yy (pitch.trans (by linarith [N.small]))
  have off := short.resolve_right (not_lt.mpr (abs_le.mpr (by
    constructor <;> linarith [abs_le.mp a, abs_le.mp b])))
  obtain ⟨z,u,v⟩ := S.site
  refine ⟨⟨z,d.physical p,?_,?_,?_⟩,⟨by change i ≠ j; rintro rfl; exact lt.ne rfl, ?_, ?_⟩⟩
  · simp only [Contact.nearFace,Contact.low,LinearIsometryEquiv.symm_apply_apply,
      transverse_center,level_center]
    exact ⟨near,yy⟩
  · simpa using u
  · simpa using v
  · linarith [C.narrow,C.small,N.small]
  intro y hy
  simp only [band,mem_Icc,Contact.midpoint,Contact.low,Contact.high,transverse_center] at hy
  refine ⟨N.pos,N.small.trans (by norm_num),(d.abs_sectionTile_angle _).trans_le (N.tilt i hi),
    (d.abs_sectionTile_angle _).trans_le (N.tilt j hj),?_,?_,?_⟩
  · simpa only [Contact.low,Contact.high,level_center] using pitch
  all_goals
    simp only [Contact.low,Contact.high,transverse_center]
    apply abs_le.mpr
    constructor <;> linarith [hy.1,hy.2,abs_lt.mp off,N.pos]

theorem NormalLine.jump {τ κ : ℝ} (C : Accuracy τ ρ η κ)
    (N : NormalLine tile d p ρ η x) (hx : x ∈ side p.1)
    (S : Active W tile d p ρ η) (full : Complete W G ρ)
    (hi : touch tile d p x i) (hj : touch tile d p x j) (lt : level tile d i < level tile d j)
    (pitch : |level tile d j - level tile d i - 1| ≤ η / 16) (δ : ℝ) :
    |signedCap δ (tile j) - signedCap δ (tile i)| * kernel d p x (topLevel tile d i) ≤
      G.lines δ d p x := by
  apply Family.pays (full.all _ (N.visible C hx S hi hj lt pitch))
  constructor <;> linarith [abs_le.mp (N.core i hi), C.split]

end SquarePacking.WastedSpace.SharpWaste.Charging
