module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MeshTransport
import Mathlib.Tactic.Ring

/-! # Telescoping the actual clipped potential along a chain of coarse observations -/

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


private theorem cancel_sections {N : ℕ} {V Z W : ℕ → ℝ≥0∞} {C : ℝ≥0∞}
    (fin : ∀ i, V i ≠ ⊤)
    (steps : (∑ i ∈ Finset.range N, (V (i + 1) + Z i)) ≤
      (∑ i ∈ Finset.range N, (V i + W i)) + C) :
    V N + ∑ i ∈ Finset.range N, Z i ≤ V 0 + ∑ i ∈ Finset.range N, W i + C := by
  let S := ∑ i ∈ Finset.range N, V i
  have size : S ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ => fin i
  have eq : S + V N = (∑ i ∈ Finset.range N, V (i + 1)) + V 0 := by
    rw [← Finset.sum_range_succ',Finset.sum_range_succ]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at steps
  apply ENNReal.le_of_add_le_add_left size
  rw [← add_assoc S,eq]
  apply le_trans _ (le_trans (add_le_add (le_refl (V 0)) steps) _)
  · exact le_of_eq (by ac_rfl)
  exact le_of_eq (by unfold S; ac_rfl)

namespace BandMesh

/-- Each index in the list can be a block endpoint or an endpoint of
a gap. The old anchors outside U are all counted at their clipped value.
Returns in R₀ pay at the start of the transition. -/
theorem physical_balance {β d w overlap : ℝ} (eq : |β| = p) (shape : PhaseAngles P δ σ β)
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (off : Msh.OffReadings σ)
    (nd : 0 ≤ d) (pw : 0 < w) {N : ℕ} {a : ℕ → ℕ} (order : Monotone a)
    (last : a N ≤ Msh.nodes.m) {U X : ℕ → Set ℝ}
    (ma : ∀ i ∈ Finset.range N, MeasurableSet (U i))
    (mx : ∀ i ∈ Finset.range N, MeasurableSet (X i))
    {R₀ : ℕ → Set ℝ} (sub : ∀ i ∈ Finset.range N, U i ⊆ Msh.anchors (a i) w ∪ R₀ i)
    (padded : ∀ i ∈ Finset.range N, ∀ z ∈ U i, ∀ t ∈ Icc 0 w, z + t ∈ X i)
    (cover : FlightCover (f true).flow (f false).flow L β overlap (Finset.range N)
      (Msh.labelsAt ∘ a) (fun i => Msh.labelsAt (a (i + 1))) X)
    {q' : ℕ → Point → ℝ} (model : ∀ i ∈ Finset.range N, Prediction P δ σ β (q' i))
    (Y : ℕ → Set ℝ) :
    let F := (f true).flow
    let G := (f false).flow
    let c := Msh.labelsAt ∘ a
    let V := fun i => Msh.anchors (a i) w
    let value := fun i => clippedValue (Msh.character β (a i)) d w
    let buffer := fun i => V (i + 1) \ (carryX F G (c i) (c (i + 1)) '' U i ∪ Y i)
    let change := fun i => ∫⁻ z in U i,
      meanTurn (physicalTurns F G (q' i) (c i) (c (i + 1))) (offsetPairs w) z
    (∑ i ∈ Finset.range N, value i (V i \ U i)) ≤
      ENNReal.ofReal d * ENNReal.ofReal H +
      (∑ i ∈ Finset.range N, (ENNReal.ofReal d * volume (buffer i) + value (i + 1) (Y i) +
        value i (R₀ i))) +
      (transportCost P δ H τ p σ d overlap (Finset.range N) +
        ENNReal.ofReal (2 * π) * ∑ i ∈ Finset.range N, change i) := by
  intro F G c V value buffer change
  have ord : Monotone c ∨ Antitone c := Msh.ordered.imp
    (fun h => h.comp order) (fun h => h.comp_monotone order)
  have steps := Msh.transport eq shape hl hs off nd pw
    (a := a) (c := fun i => a (i + 1)) (separated_chain ord (Finset.range N))
    (fun _ hi => (order (Finset.mem_range.mp hi).le).trans last)
    (fun _ hi => (order (Finset.mem_range.mp hi)).trans last) ma mx sub padded cover model Y
  have fin (i) : Msh.potential β d w (a i) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (Msh.potential_bound β w nd _)
  apply le_trans _ (add_le_add (add_le_add (Msh.potential_bound β w nd (a 0)) le_rfl) le_rfl)
  apply le_trans le_add_self
  apply cancel_sections (N := N) (V := fun i => Msh.potential β d w (a i)) fin
  exact steps.trans_eq (by
    apply congrArg (· + _)
    exact Finset.sum_congr rfl fun _ _ => by simp only [add_assoc]; rfl)

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
