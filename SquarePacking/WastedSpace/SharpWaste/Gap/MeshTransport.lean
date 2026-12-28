module

public import SquarePacking.WastedSpace.SharpWaste.Gap.CoveredPaths
public import SquarePacking.WastedSpace.SharpWaste.Gap.MeshStretch
import Mathlib.Tactic.Linarith

/-! # Summed transport of the physical clipped integral on the selected mesh -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q S σ η y B H τ : ℝ} {T : Set ℝ}
variable {side : Bool} {l u t short E v e rate b allowance : ℝ} {g stride m : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R false side p q y l u B H τ t short S η E g stride m v e rate b allowance ok)


def phaseConstant : ℝ := Classical.choose covered_phase

theorem phaseConstant_pos : 0 < phaseConstant := (Classical.choose_spec covered_phase).1

namespace BandMesh

def transportCost (P : Packing (Fin n) L L) (δ H τ p σ d overlap : ℝ) (I : Finset ℕ) :=
  (ENNReal.ofReal d + 8) * (I.card * (2 * sectionAllowance L H τ p σ) +
    ∫⁻ t, lineFlux (returnVelocity P δ) t) +
    2 * ENNReal.ofReal (phaseConstant * overlap * P.waste)

/-- Transport any windows starting in the old anchors or the extra
set R₀. Pay the latter at their initial clipped value. At the new section
Y can be treated separately from the uncovered boundary. -/
theorem transport {β d w overlap : ℝ} (eq : |β| = p) (shape : PhaseAngles P δ σ β)
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (off : Msh.OffReadings σ)
    (nd : 0 ≤ d) (pw : 0 < w) {I : Finset ℕ} {a c : ℕ → ℕ}
    (ord : SeparatedSteps I (Msh.labelsAt ∘ a) (Msh.labelsAt ∘ c))
    (first : ∀ i ∈ I, a i ≤ Msh.nodes.m) (last : ∀ i ∈ I, c i ≤ Msh.nodes.m)
    {U X : ℕ → Set ℝ} (ma : ∀ i ∈ I, MeasurableSet (U i))
    (mx : ∀ i ∈ I, MeasurableSet (X i))
    {R₀ : ℕ → Set ℝ} (sub : ∀ i ∈ I, U i ⊆ Msh.anchors (a i) w ∪ R₀ i)
    (padded : ∀ i ∈ I, ∀ z ∈ U i, ∀ t ∈ Icc 0 w, z + t ∈ X i)
    (cover : FlightCover (f true).flow (f false).flow L β overlap I
      (Msh.labelsAt ∘ a) (Msh.labelsAt ∘ c) X)
    {q' : ℕ → Point → ℝ} (model : ∀ i ∈ I, Prediction P δ σ β (q' i)) (Y : ℕ → Set ℝ) :
    let F := (f true).flow
    let G := (f false).flow
    let j := Msh.labelsAt ∘ a
    let k := Msh.labelsAt ∘ c
    let debit := fun i => Msh.anchors (a i) w \ U i
    let buffer := fun i => Msh.anchors (c i) w \ (carryX F G (j i) (k i) '' U i ∪ Y i)
    let change := fun i => ∫⁻ z in U i,
      meanTurn (physicalTurns F G (q' i) (j i) (k i)) (offsetPairs w) z
    (∑ i ∈ I, (Msh.potential β d w (c i) +
      clippedValue (Msh.character β (a i)) d w (debit i))) ≤
      (∑ i ∈ I, (Msh.potential β d w (a i) + ENNReal.ofReal d * volume (buffer i) +
        clippedValue (Msh.character β (c i)) d w (Y i) +
        clippedValue (Msh.character β (a i)) d w (R₀ i))) +
      (transportCost P δ H τ p σ d overlap I + ENNReal.ofReal (2 * π) * ∑ i ∈ I, change i) := by
  intro F G j k debit buffer change
  have hp := (shape.1.trans_le shape.2.1).trans_le shape.single.1
  have pair := matched_transverse f hl hp hs false
  obtain ⟨D,est,cost⟩ := (Classical.choose_spec covered_phase).2 hl hs shape pair cover
  have ends := cover.ends pair hl hs shape
  have stretch := Msh.stretch_budget eq shape hl hs off ord first last mx
    (fun i hi => (ends i hi).1) (fun i hi => (ends i hi).2)
  have mc (i) : Measurable (Msh.character β i) := leafCharacter_measurable hl G β _
  have unit (i x) : ‖Msh.character β i x‖ = 1 := norm_flightCharacter ..
  let fee := fun i => anchorFee F G (j i) (k i) d w (U i) (X i)
    (physicalTurns F G (q' i) (j i) (k i)) (D i)
  have charged : (∑ i ∈ I, fee i) ≤ transportCost P δ H τ p σ d overlap I +
      ENNReal.ofReal (2 * π) * ∑ i ∈ I, change i := by
    unfold fee anchorFee
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      ← Finset.mul_sum,← add_assoc]
    exact add_le_add (add_le_add (mul_le_mul_right stretch _) (mul_le_mul_right cost _)) le_rfl
  apply le_trans _ (add_le_add le_rfl charged)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have finish : Msh.anchors (c i) w ⊆ carryX F G (j i) (k i) '' U i ∪ Y i ∪ buffer i := by
    intro z hz
    exact or_iff_not_imp_left.mpr fun h => ⟨hz,h⟩
  let V := Msh.anchors (a i) w
  let value := clippedValue (Msh.character β (a i)) d w
  have source : debit i ∪ U i ⊆ V ∪ R₀ i :=
    union_subset (sdiff_subset.trans subset_union_left) (sub i hi)
  have split : value (V ∪ R₀ i) ≤ value V + value (R₀ i) := lintegral_union_le ..
  refine (clipped_step pair (j i) (k i) nd pw (mc _) (unit _) (mc _) (unit _) (est i hi).1
    (ma i hi) (mx i hi) (padded i hi) (fun x hx => (est i hi).2 x hx _ (model i hi))
    disjoint_sdiff_left source finish).trans ?_
  apply (add_le_add (add_le_add split le_rfl) le_rfl).trans
  unfold value V potential fee
  exact le_of_eq (by ac_rfl)

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
