module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Tube
public import SquarePacking.WastedSpace.SharpWaste.ComparisonEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Continuity across both edges of every slab

The comparison acts on the already clipped discrepancy. Its cap
and change bound apply even in the middle of an interpolation.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

theorem continuous_patched {S : Finset ℝ} (sep : Spaced S) {P : ℝ → ℝ}
    (h : Continuous P) : Continuous (patched S P) := by
  classical
  let C : Option ↥S → Set ℝ
    | none => {x | outside S x}
    | some c => slab c
  apply (locallyFinite_of_finite C).continuous
  · apply eq_univ_of_forall
    intro x
    by_cases o : outside S x
    · exact mem_iUnion.mpr ⟨none,o⟩
    unfold outside at o
    push Not at o
    obtain ⟨c,hc,hx⟩ := o
    exact mem_iUnion.mpr ⟨some ⟨c,hc⟩,show x ∈ slab c from
      ⟨by linarith [(abs_lt.mp hx).1],by linarith [(abs_lt.mp hx).2]⟩⟩
  · rintro (_ | c)
    · change IsClosed {x | ∀ c ∈ S, 1 / 8 ≤ |x - c|}
      simp only [ofPred_forall]
      exact isClosed_iInter fun c => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_id.sub continuous_const).abs
    exact isClosed_Icc
  rintro (_ | c)
  · exact h.continuousOn.congr fun _ hx => patched_outside hx _
  have cont : Continuous (interpolate P (c.val - 1 / 8) (c.val + 1 / 8)) := by
    unfold interpolate
    fun_prop
  exact cont.continuousOn.congr (patched_on sep P c.property)

def compareAt (K s τ p : ℝ) := min K (max (|s| - τ - p) 0)

theorem compareAt_contract (K s τ p q : ℝ) :
    |compareAt K s τ p - compareAt K s τ q| ≤ |p - q| := by
  apply (abs_min_sub_min_le_max ..).trans
  refine max_le (by rw [sub_self, abs_zero]; exact abs_nonneg _) ?_
  apply (abs_max_sub_max_le_abs ..).trans
  rw [sub_sub_sub_cancel_left, abs_sub_comm]

namespace Tube

variable {ι : Type} {tile : ι → UnitSquare} {δ ρ η κ τ B H : ℝ}
    {Q : Tube tile δ} {R : Work} {α : Type*} {Z : Windows α} {z : α}

theorem Ready.continuous (r : Q.Ready R ρ η κ B H)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) : Continuous (Q.value R) := by
  have cm : Continuous Q.mean := continuous_wallMean _ _ r.weight.toSectionWeight
    (sectionAngle_smooth hd hp Q.d).continuous
  have cp := continuous_patched r.slabs.separated (cm.sub (continuous_const (y := Q.slope))).abs
  have cf : LipschitzWith 1 Q.transform := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [Real.dist_eq] using r.contract x y
  exact cf.continuous.comp ((cp.sub continuous_const).max continuous_const)

theorem value_comparison {K : ℝ} (eq : Q.transform = compareAt K Q.slope (Q.floor / Q.M))
    (t : ℝ) : Q.value R t = comparison K Q.slope (Q.floor / Q.M)
      (patched R.centers Q.discrepancy t) := by
  unfold value profile
  rw [eq]
  rfl

end Tube

end SquarePacking.WastedSpace.SharpWaste.Charging
