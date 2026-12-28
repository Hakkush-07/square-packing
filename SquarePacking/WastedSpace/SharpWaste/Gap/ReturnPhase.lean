module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Relating the affine phase error to the transported phase -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real

def frameOffset (γ : ℝ) (p : Point) := sin γ * p.1 + (1 - cos γ) * p.2

theorem offset_phase (γ : ℝ) (w : ℂ) (p : Point) :
    affinePhase (highFrame γ) w p = gridPhase (frameOffset γ p) * w := by
  rw [affinePhase]
  have eq : p.2 - ((highFrame γ).coord p).2 = frameOffset γ p := by
    simp only [UnitSquare.coord,highFrame,Prod.fst_zero,Prod.snd_zero,frameOffset]
    ring
  rw [eq]

variable {ι : Type*} {tile : ι → UnitSquare} {s γ : ℝ} {v : Point → ℝ}

theorem offset_integral (F : TransverseFlow v s) (cv : Continuous v) (γ y t : ℝ) :
    (∫ u in s..t, frameRate γ v (F.sectionPath y u)) =
      frameOffset γ (F.sectionPath y s) - frameOffset γ (F.sectionPath y t) := by
  have der (u) : HasDerivAt (fun t => -frameOffset γ (F.sectionPath y t))
      (frameRate γ v (F.sectionPath y u)) u := by
    have h := (((F.velocity u y).const_mul (sin γ)).add
      ((hasDerivAt_id' u).const_mul (1 - cos γ))).neg
    rw [mul_one] at h
    exact h
  have cont : Continuous (fun u => frameRate γ v (F.sectionPath y u)) :=
    ((continuous_const.mul (cv.comp (F.continuous_sectionPath y))).add continuous_const).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => der u)
    (cont.intervalIntegrable s t),neg_sub_neg]

/-- The initial phase multiplier cancels before comparing norms.
There is no integration error in the correction. -/
theorem return_error_eq (F : TransverseFlow v s) (cv : Continuous v)
    (dis : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (cut : ∀ i, (tile i).inclination ≤ slopeCutoffAngle) (γ : ℝ) (w : ℂ) (y t : ℝ) :
    affineError tile (highFrame γ) w (F.sectionPath y t) =
      ‖correctedPhase F tile .vertical (frameRate γ v) y t -
        affinePhase (highFrame γ) w (F.sectionPath y s)‖ := by
  let p := F.sectionPath y t
  have eq : TransportDirection.vertical.phase tile p = verticalCharacter tile p :=
    phase_agreement dis (fun i _ => cut i)
  rw [affineError,correctedPhase,offset_integral F cv,eq,offset_phase,offset_phase]
  let a := frameOffset γ (F.sectionPath y s)
  let b := frameOffset γ p
  have shift : gridPhase a * w = gridPhase b * w * gridPhase (a - b) := by
    rw [mul_right_comm,← gridPhase_add,add_sub_cancel]
  rw [shift,← sub_mul,norm_mul,norm_gridPhase,mul_one]

theorem return_error_le (F : TransverseFlow v s) (cv : Continuous v)
    (dis : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (cut : ∀ i, (tile i).inclination ≤ slopeCutoffAngle)
    {y a b : ℝ} {D : ℝ≥0∞}
    (bound : ‖correctedPhase F tile .vertical (frameRate γ v) y b -
      correctedPhase F tile .vertical (frameRate γ v) y a‖ₑ ≤ D) (w : ℂ) :
    ENNReal.ofReal (affineError tile (highFrame γ) w (F.sectionPath y b)) ≤
      ENNReal.ofReal (affineError tile (highFrame γ) w (F.sectionPath y a)) + D := by
  rw [return_error_eq F cv dis cut,return_error_eq F cv dis cut]
  rw [← ofReal_norm] at bound
  apply le_trans _ (add_le_add le_rfl bound)
  rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),add_comm _ ‖_ - _‖]
  exact ENNReal.ofReal_le_ofReal (norm_sub_le_norm_sub_add_norm_sub ..)

end SquarePacking.WastedSpace.SharpWaste.Gap
