module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnBalance
public import SquarePacking.WastedSpace.SharpWaste.Gap.OrdinaryPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The clipped balance on the ordinary blocks and intervening gaps -/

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

variable {β radius err W pad width clip w : ℝ} {k' : ℕ} {U : Set ℝ}

/-- Use the binary prediction throughout each retained block and the
full smooth source across a gap. Drop only the nonnegative gap debits. -/
theorem coarse_balance (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β)
    (pk : 0 < stride) (pd : 0 < d) (hy : y ∈ Icc 0 L) (board : Icc 0 L ⊆ Icc s r)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y (radius * x ^ 12)
      (1 / x ^ 2) (x ^ 11) width U z)
    (step : |stride * v| = x ^ 12 / (d * a)) (band : u - l ≤ (S + 1) * x ^ 24)
    (off : Msh.OffReadings (4 * a / x ^ 12))
    (cap : clip ∈ Icc (0 : ℝ) 1) (pw : 0 < w) :
    let C := Msh.nodes
    let σ := 4 * a / x ^ 12
    let R := Msh.returnValue β clip pad w
    (∑ i ∈ C.wholeStarts, Msh.sweptValue β clip pad w i (i + g)) ≤
      ENNReal.ofReal clip * ENNReal.ofReal (η * x ^ 24) +
      (ENNReal.ofReal clip * ENNReal.ofReal (9 * err * x ^ 24 + 4 * C.coarse.m * w) +
        ((∑ i ∈ C.wholeStarts, R i (i + g)) + ∑ i ∈ Msh.gaps, R i (i+1))) +
      (ENNReal.ofReal (err * x ^ 24) + ENNReal.ofReal (2 * π) *
        ((∑ i ∈ C.wholeStarts, Msh.ordinaryVariation pad w i (binarySource P β σ)) +
          ∑ i ∈ Msh.gaps, Msh.windowVariation pad w i (i+1) (phaseSource P β δ))) := by
  classical
  intro C σ R
  let j := C.coarse.node
  let pred := fun i => if i ∈ C.wholeStarts then binarySource P β σ else phaseSource P β δ
  have model (k) (_ : k ∈ Finset.range C.coarse.m) : Prediction P δ σ β (pred (j k)) := by
    unfold pred
    split
    · exact .inr rfl
    exact .inl rfl
  have cost := Msh.return_balance ready hl hs eq shape pk pd hy board test step band off cap pw
    C.coarse.mono C.coarse.strict C.coarse_last.le model
  let costAt := fun i k => Msh.windowVariation pad w i k (pred i)
  have change : (∑ k ∈ Finset.range C.coarse.m, costAt (j k) (j (k+1))) =
      (∑ i ∈ C.wholeStarts, Msh.ordinaryVariation pad w i (binarySource P β σ)) +
        ∑ i ∈ Msh.gaps, Msh.windowVariation pad w i (i+1) (phaseSource P β δ) := by
    apply (C.coarse_sum costAt).trans
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro i hi
      dsimp only [costAt,pred]
      simp only [hi,↓reduceIte]
      rfl
    refine Finset.sum_congr rfl fun i hi => ?_
    have no : i ∉ C.wholeStarts := fun hit =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mp hit).1
    simp only [costAt,pred,no,↓reduceIte]
  rw [← change,show (∑ i ∈ C.wholeStarts, R i (i + g)) + ∑ i ∈ Msh.gaps, R i (i+1) =
    _ from (C.coarse_sum R).symm]
  apply le_trans _ cost
  exact le_self_add.trans_eq (C.coarse_sum (Msh.sweptValue β clip pad w)).symm

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
