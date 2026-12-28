module

public import SquarePacking.WastedSpace.Transition.PhysicalLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An unwrapped line pays for the exit phase -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste

/-- On low-energy lines the predicted lift cannot make a full turn
unless either the straightening error or the speed error is large.
Both errors are charged at a rate proportional to the shift. -/
private theorem capped_chord {k : ℕ} {r v : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1 / 8) (hv : v ≤ 0)
    {e : ℝ≥0∞} (bound : ENNReal.ofReal (-v) ≤ ENNReal.ofReal (4 / 7) + e) :
    ENNReal.ofReal r ≤ min (ENNReal.ofReal r) ‖gridPhase (k + r) - gridPhase v‖ₑ +
      ENNReal.ofReal (8 * r) * e := by
  rcases le_total (ENNReal.ofReal (1 / 8)) e with high | small
  · apply le_add_left
    apply le_trans _ (mul_le_mul_right high (ENNReal.ofReal (8 * r)))
    rw [← ENNReal.ofReal_mul (by positivity),show 8 * r * (1 / 8) = r by ring]
  apply le_add_right
  refine le_min le_rfl (le_trans ?_ (shortfall_le_chord k r hv))
  rw [shortfall,le_min_iff]
  refine ⟨le_rfl,?_⟩
  apply le_trans _ (tsub_le_tsub_left (bound.trans (add_le_add le_rfl small)) _)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),← ENNReal.ofReal_sub _ (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

variable {k n : ℕ} {r τ s D : ℝ} {P : Packing (Fin n) (k + r) (k + r)}

theorem exit_cost (hr : 0 ≤ r) (hu : r ≤ 1 / 8) (ht : 0 < τ) (hs : τ ≤ 1 / 2)
    (d : TransportDirection) {v : Point → ℝ} (F : TransverseFlow v s)
    (start : s ≤ k + r) (x : ℝ) (low : x ∈ lowLines P d)
    (disp : ∀ t, |F.position t (F.label (x, k + r)) - x| ≤ D) :
    let tile := P.pinwheelCompletion
    let q := gridPhaseRate d tile τ
    let L := (k : ℝ) + r
    ENNReal.ofReal r ≤ min (ENNReal.ofReal r)
      ‖d.phase tile (x,L) - gridPhase (F.predictedLift q (x,L))‖ₑ +
      ENNReal.ofReal (8 * r) * (lineMass d (speedError P τ (actualTilt P)) x +
        stripVariation q D x) := by
  intro tile q L
  have hl : 0 ≤ L := by unfold L; positivity
  have hw : d.width L L = L := by cases d <;> rfl
  have hh : d.height L L = L := by cases d <;> rfl
  have edge := d.pinwheel_phase_on_boundary P hl hl (x := x) (t := L)
    (by rw [hw]; exact low.1) (Or.inr hh.symm)
  unfold tile
  rw [edge]
  obtain ⟨sign,price⟩ := exit_lift P.pinwheelCompletion (P.pinwheelCompletion_disjoint hl hl)
    d ht.le k start F x disp
  apply capped_chord hr hu sign
  rw [← add_assoc]
  exact price.trans (add_le_add (low_speed P d ht hs low) le_rfl)

end SquarePacking.WastedSpace.Transition
