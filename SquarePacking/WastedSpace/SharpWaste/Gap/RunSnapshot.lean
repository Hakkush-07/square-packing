module

public import SquarePacking.WastedSpace.SharpWaste.Gap.RunWidths
public import SquarePacking.WastedSpace.SharpWaste.Gap.JointVariation
public import SquarePacking.WastedSpace.SharpWaste.Gap.PhysicalFields
import Mathlib.Tactic.Linarith

/-! # The interval tests and transverse restart use the same exceptional set -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {p q S σ η y B H τ : ℝ} {T : Set ℝ}

def MatchesRun (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) (p q y τ z : ℝ) (U : Snapshot L y τ) :=
  let b := q * (1 / x ^ 6)
  let c := (f j).flow.label (z,y)
  WidthMatch U (fun side => spanWidth P (axis j) (f j).flow p y side z) ∧
    U.Reads 1 (fun t => high P (axis j) p (move (f j).flow y t z, t)) ∧
    U.Reads (p - 2 * b) (fun t => restartField (windows f) R (long f) (axis (!j)) p b
      ((axis (!j)).physical (t, (f j).flow.position t c)))

theorem ObservedRun.snapshot {z : ℝ} (obs : ObservedRun f R j p q y B H τ T z)
    (pp : 0 < p) (hy : y ∈ Icc 0 L) (pb : 0 < B) :
    ∃ U, MatchesRun f R j p q y τ z U := by
  obtain ⟨inside,_,_,W,mw,cw,ok,I,J',ci,cj,ni,nj,si,sj,agree⟩ := obs
  let U : Snapshot L y τ := {
    run := fun side => if side then J' else I
    interval := by intro side; cases side <;> assumption
    nonempty := by intro side; cases side <;> assumption
    below := si.trans (Icc_subset_Icc le_rfl (sub_le_self _ pb.le))
    above := sj.trans (Icc_subset_Icc (le_add_of_nonneg_right pb.le) le_rfl)
    bad := W
    measurable := mw
    small := cw }
  have lo (t) (m : t ∈ U.run false) : t < y := by linarith [(si m).2]
  have hi (t) (m : t ∈ U.run true) : y < t := by linarith [(sj m).1]
  refine ⟨U,match_widths pp hy lo hi agree,agree,?_⟩
  intro t ht good
  let b := q * (1 / x ^ 6)
  have eq : truncate p b (rowSignal f R (!j) (move (f j).flow y t z) t) =
      (U.run false ∪ U.run true).indicator (fun _ => (1 : ℝ)) t :=
    (ok t ht good ⟨inside t ht,ht⟩).1.1.2.1.trans (agree t ht good)
  simp only [restartField,LinearIsometryEquiv.symm_apply_apply]
  change (p - 2 * b) * truncate p b (rowSignal f R (!j) (move (f j).flow y t z) t) = _
  rw [eq]
  by_cases m : t ∈ U.run false ∪ U.run true <;> simp [m,b]

theorem matched_transverse (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (hl : 0 ≤ L) (hp : 0 < δ) (cap : δ ≤ slopeCutoffAngle) (j : Bool) :
    TransversePair (f (!j)).flow (f j).flow := by
  obtain ⟨_,_,smooth⟩ := packing_flow
  have hd := P.pinwheelCompletion_disjoint hl hl
  have hs : δ ≤ π / 8 := by unfold slopeCutoffAngle at cap; linarith [pi_pos]
  refine ⟨(smooth _ hd hp hs _).1,(smooth _ hd hp hs _).1,?_,?_⟩
  · intro z
    cases j <;> simp [axis,TransportDirection.sectionVelocity]
  intro z
  exact (flow_speed hd hp hs _ z).trans (by unfold slopeCutoffAngle at cap; linarith [pi_le_four])

end SquarePacking.WastedSpace.SharpWaste.Gap
