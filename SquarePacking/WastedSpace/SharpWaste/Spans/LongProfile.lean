module

public import SquarePacking.WastedSpace.SharpWaste.Spans.MaterialLoss
public import SquarePacking.WastedSpace.SharpWaste.Spans.LabelSum
public import SquarePacking.WastedSpace.SharpWaste.Spans.UniformTravel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From each grid cell to its original labels

The budget in the floor is exactly the swept density of that cell.
Both trajectory and straight errors refer to the uncut profile.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

variable {n : ℕ} {L δ K J A ρ ξ D h γ β W M e α s r : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s}
    {S : Finset ℤ} {Q : ↥S → Tube P.pinwheelCompletion δ}

theorem grid_budget (grid : LongGrid F r W M e α β K J A ρ ξ D h γ S Q)
    (i : ↥S) : (Q i).budget ≤ β := by
  have a := grid.tube i
  have b := (grid.retained i).2.1
  unfold Tube.budget Restart.swept
  rw [a.left,a.right,a.start,a.stop]
  simp only [Function.comp_apply,a.pos,a.axis]
  exact b

theorem grid_member (grid : LongGrid F r W M e α β K J A ρ ξ D h γ S Q)
    {i : ↥S} {y : ℝ} (hy : y ∈ labels W i) (t : ℝ) :
    F.position t y ∈ closedStrip (Q i) t := by
  have a := grid.tube i
  rw [closedStrip,a.left,a.right,a.pos]
  exact ⟨(F.strictMono_position t hy.1).le,(F.strictMono_position t hy.2).le⟩

def pathLoss {ι : Type} {tile : ι → UnitSquare} (g : Point → ℝ)
    (Q : Tube tile δ) (R : Work) (z : ℝ → ℝ) :=
  ∫⁻ t in Icc R.first R.last, ENNReal.ofReal |g (z t,t) - uncut Q R t|

theorem path_compare {ι : Type} {tile : ι → UnitSquare} (g : Point → ℝ) (cg : Continuous g)
    (Q : Tube tile δ) (R : Work) (z : ℝ → ℝ) (cz : Continuous z) (y : ℝ)
    {b : ℝ≥0∞} (bound : (∫⁻ t, ENNReal.ofReal |g (z t, t) - g (y, t)|) ≤ b) :
    pathLoss g Q R (fun _ => y) ≤ pathLoss g Q R z + b := by
  let f := fun t => ENNReal.ofReal |g (z t,t) - g (y,t)|
  have mf : Measurable f := ((cg.comp (cz.prodMk continuous_id')).sub
    (cg.comp (continuous_const.prodMk continuous_id'))).abs.measurable.ennreal_ofReal
  apply le_trans _ (add_le_add le_rfl
    ((setLIntegral_le_lintegral (Icc R.first R.last) f).trans bound))
  unfold pathLoss
  rw [← lintegral_add_right _ mf]
  apply lintegral_mono
  intro t
  have h := abs_sub_le (g (y,t)) (g (z t,t)) (uncut Q R t)
  rw [abs_sub_comm (g (y,t)) (g (z t,t)),add_comm] at h
  exact (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_add_le ..)

end SquarePacking.WastedSpace.SharpWaste.Spans
