module

public import SquarePacking.WastedSpace.SharpWaste.Gap.AcrossDrift
public import SquarePacking.WastedSpace.SharpWaste.Gap.AcrossLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Moving the clipped return statistic from before a gap to after it -/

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

variable {β m w pad radius W err width : ℝ} {k' : ℕ} {U : Set ℝ}

/-- Only the transported windows are used on the new section. A single
flight cover of the fine mesh suffices for every gap. -/
theorem across_transport (ready : Ready P δ x p a S η τ radius err W pad d k')
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (eq : |β| = p)
    (shape : PhaseAngles P δ (4 * a / x ^ 12) β)
    (pk : 0 < stride) (pd : 0 < d) (hy : y ∈ Icc 0 L) (board : Icc 0 L ⊆ Icc s r)
    (test : ∀ z, ok z → FlightTest (f true).flow (f false).flow r y (radius * x ^ 12)
      (1 / x ^ 2) (x ^ 11) width U z)
    (step : |stride * v| = x ^ 12 / (d * a)) (band : u - l ≤ (S + 1) * x ^ 24)
    (off : Msh.OffReadings (4 * a / x ^ 12)) (pb : 0 < b) (sb : b ≤ 1)
    (nm : 0 ≤ m) (pw : 0 < w) :
    let T := Msh.traceValue β (b ^ 2) m w
    (∑ i ∈ Msh.gaps, T (i + 1) (i + 1 + g)) ≤ (∑ i ∈ Msh.gaps, T i (i + (1 + g))) +
      ENNReal.ofReal (b ^ 2) * ((∑ i ∈ Msh.gaps, volume (Msh.newHigh i)) +
        ENNReal.ofReal (5 * err * x ^ 24 + Msh.gaps.card * (8 * w + 4 * m))) +
      (ENNReal.ofReal (err * x ^ 24) +
        ENNReal.ofReal (2 * π) * ∑ i ∈ Msh.gaps, Msh.acrossVariation β pad m w i) := by
  intro T
  let F := (f true).flow
  let G := (f false).flow
  let c := Msh.labelsAt
  let I := Finset.range Msh.nodes.m
  let X := fun i => Interior G L (velocity a x) pad (c i) (c (i + 1))
  let A := Msh.across pad m w
  let Q := fun i => physicalTurns F G (phaseSource P β δ) (c i) (c (i + 1))
  have pair : TransversePair F G := matched_transverse f hl
    ((shape.1.trans_le shape.2.1).trans_le shape.single.1) hs false
  have sub : Msh.gaps ⊆ I := Finset.sdiff_subset
  have strict : StrictMonoOn id (Iic Msh.nodes.m) := strictMono_id.strictMonoOn _
  obtain ⟨cover,edges⟩ := Msh.grid_paths ready hl hs eq shape pk pd hy board test step band
    monotone_id strict (le_refl Msh.nodes.m)
  have loss := Msh.across_missed ready hl hs eq shape hy nm pw.le pk pd off edges
  obtain ⟨D,est,cost⟩ := (Classical.choose_spec covered_phase).2 hl hs shape pair cover
  have ends := cover.ends pair hl hs shape
  have mx (i) : MeasurableSet (X i) := measurableSet_Icc
  have seq : SeparatedSteps I (Msh.labelsAt ∘ id) (Msh.labelsAt ∘ (fun i => i + 1)) :=
    separated_chain Msh.ordered I
  have stretch := Msh.stretch_budget eq shape hl hs off seq
    (fun _ hi => (Finset.mem_range.mp hi).le) (fun _ hi => Finset.mem_range.mp hi)
    (fun i _ => mx i)
    (fun i hi => (ends i hi).1) (fun i hi => (ends i hi).2)
  have price := ready.transport (b ^ 2) (pow_le_one₀ pb.le sb) _
    (Msh.selected_count pk pd strict (le_refl Msh.nodes.m))
  let fee := fun i => anchorFee F G (c i) (c (i + 1)) (b ^ 2) w (A i) (X i) (Q i) (D i)
  have charged : (∑ i ∈ Msh.gaps, fee i) ≤ ENNReal.ofReal (err * x ^ 24) +
      ENNReal.ofReal (2 * π) * ∑ i ∈ Msh.gaps, Msh.acrossVariation β pad m w i := by
    unfold fee anchorFee
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      ← Finset.mul_sum,← add_assoc]
    apply add_le_add _ le_rfl
    apply le_trans _ price
    exact add_le_add (mul_le_mul_right ((Finset.sum_le_sum_of_subset sub).trans stretch) _)
      (mul_le_mul_right ((Finset.sum_le_sum_of_subset sub).trans cost) _)
  have mc (i) : Measurable (Msh.character β i) := leafCharacter_measurable hl G β _
  have unit (i z) : ‖Msh.character β i z‖ = 1 := norm_flightCharacter ..
  have empty (H : ℝ → ℂ) : clippedValue H (b ^ 2) w ∅ = 0 := by simp [clippedValue]
  apply le_trans _ (add_le_add (add_le_add le_rfl (mul_le_mul_right loss _)) charged)
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have start : ∅ ∪ A i ⊆ Msh.returnCore m w i (i + (1 + g)) :=
    union_subset (empty_subset _) (Msh.across_sub hy nm pw.le _ _)
  have finish : Msh.returnCore m w (i + 1) (i + 1 + g) ⊆
      carryX F G (c i) (c (i + 1)) '' A i ∪ ∅ ∪ Msh.acrossMissed pad m w i := by
    intro z hz
    exact or_iff_not_imp_left.mpr fun miss => ⟨hz,fun hit => miss (.inl hit)⟩
  have cmp := clipped_step pair (c i) (c (i + 1)) (sq_nonneg b) pw
    (mc (i + 1)) (unit _) (mc i) (unit _) (est i (sub hi)).1
    (Msh.across_measurable pair pad m w i) (mx i)
    (fun z hz t ht => Msh.across_interior hy nm pw.le pad i ⟨z,hz,t,ht,rfl⟩)
    (Q := Q i) (fun z hz => (est i (sub hi)).2 z hz _ (.inl rfl))
    (by simp) start finish
  rw [empty,empty,add_zero,add_zero] at cmp
  exact cmp

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
