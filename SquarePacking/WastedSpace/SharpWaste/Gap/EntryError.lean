module

public import SquarePacking.WastedSpace.SharpWaste.Gap.VisitTurns
public import SquarePacking.WastedSpace.SharpWaste.Gap.OrdinaryScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Timing error in original coordinates on a single growth block -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q S η y B τ a : ℝ}
variable {side : Bool} {l u t short E v e b allowance : ℝ} {g stride d : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R false side p q y l u B (η * x ^ 24) (τ * x ^ 12) t
      short S η E g stride (stride * d) v e (a / x ^ 12) b allowance ok)

open CoverGrid

namespace BandMesh


variable {pad w radius err W β width : ℝ} {i k' : ℕ} {U : Set ℝ}

/-- At each point sum the signed durations from its first visit, in the
original coordinates of the block. -/
def entryTurns (β : ℝ) (i : ℕ) :=
  let c := fun j => Msh.labelsAt (i + j)
  visitTurns (Msh.blockRun i)
    (fun j => stepTurns (f true).flow (f false).flow β (c 0) (c j) (c (j + 1))) g

theorem entryTurns_measurable (pair : TransversePair (f true).flow (f false).flow)
    (β : ℝ) (i : ℕ) : Measurable (Msh.entryTurns β i) :=
  visitTurns_measurable (fun j => ((Msh.intervals (i + j)).pull_interval pair _ _ _).measurableSet)
    (fun _ => pair.step_turns_measurable ..) g

/-- Compare to observed occupation, then pay for the union of all
deletions once. The window union need not be a single interval. -/
theorem entry_error (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β)
    (hy : y ∈ Icc 0 L) (board : Icc 0 L ⊆ Icc s r)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y (radius * x ^ 12)
      (1 / x ^ 2) (x ^ 11) width U z)
    (step : |stride * v| = x ^ 12 / (d * a))
    (hi : i ∈ Msh.nodes.wholeStarts) (pw : 0 < w)
    (tick : tickError x (stride * v) ≤ |stride * v|)
    {V : Set ℝ} (mv : MeasurableSet V) (keep : V ⊆ Msh.paddedStarts pad w i (i + g)) :
    let F := (f true).flow
    let G := (f false).flow
    let c := Msh.labelsAt
    let σ := 4 * a / x ^ 12
    let low := physicalTurns F G (phaseSource P β σ) (c i) (c (i + g))
    let raw := physicalTurns F G (binarySource P β σ) (c i) (c (i + g))
    let K := ENNReal.ofReal (1 - cos p)
    (∫⁻ z in windowPoints w V, ENNReal.ofReal |raw z - (Msh.entryTurns β i z + low z)|) ≤
      2 * (K * Msh.ordinaryHistory i + ENNReal.ofReal (g * |stride * v|) *
        (K * Msh.withdrawals i)) := by
  intro F G c σ low raw K
  let X := windowPoints w V
  let Δ := stride * v
  let t := fun j => stepTurns F G β (c i) (c (i + j)) (c (i + (j + 1)))
  have mx : MeasurableSet X := windowPoints_measurable mv pw.le
  have pair : TransversePair F G := matched_transverse f hl
    ((shape.1.trans_le shape.2.1).trans_le shape.single.1) hs false
  have cap : σ ≤ π / 8 := by
    unfold slopeCutoffAngle at hs
    exact (shape.2.1.trans (shape.single.1.trans hs)).trans (by linarith [pi_pos])
  obtain ⟨path,close⟩ := Msh.padded_clock ready hl hs eq shape hy board test step hi 0 keep
  have history := block_turn_error pair P β hl hy shape.1 cap
    (fun j => c (i + j)) (fun j => Msh.intervals (i + j)) side mx path
  dsimp only at history
  have sc : 1 - cos β = 1 - cos p := by rw [← eq,cos_abs]
  rw [Msh.history_charge eq hi,sc] at history
  have mi (j) : MeasurableSet (Msh.blockRun i j) :=
    ((Msh.intervals (i + j)).pull_interval pair _ _ _).measurableSet
  have nk : 0 ≤ 1 - cos p := sub_nonneg.mpr (cos_le_one _)
  have amount (z) (hz : z ∈ X) : (∑ j ∈ Finset.range g, |t j z|) ≤
      2 * (g * |Δ|) * (1 - cos p) := by
    have bound := close z hz
    simp only [sc,mul_zero,sub_zero] at bound
    apply bound.trans
    rw [mul_comm _ (1 - cos p),mul_left_comm 2 (g : ℝ)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by unfold Δ; linarith) (Nat.cast_nonneg _)) nk
  simp_rw [show ∀ z, raw z - (Msh.entryTurns β i z + low z) =
    raw z - low z - Msh.entryTurns β i z by intro z; ring]
  apply (visit_error mi mx amount (f := fun z => raw z - low z)).trans
  rw [mul_add,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat]
  simp only [mul_assoc]
  exact add_le_add (history.trans (le_mul_of_one_le_left zero_le (by norm_num))) le_rfl

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
