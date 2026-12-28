module

public import SquarePacking.WastedSpace.SharpWaste.Gap.AnchorTransport
public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A transition of the clipped integral between two observed sections -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Filter Spans
open scoped Interval Topology

variable {v w g : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}

open Real

def anchorFee (F : TransverseFlow v s) (G : TransverseFlow w r)
    (a b d l : ℝ) (A X : Set ℝ) (Q : ℝ → ℝ) (E : ℝ → ℝ≥0∞) :=
  (ENNReal.ofReal d + 8) * (∫⁻ x in X, carryDistortion F G a b x) +
    (2 * (∫⁻ t in X, E t) +
      ENNReal.ofReal (2 * π) * ∫⁻ x in A, meanTurn Q (offsetPairs l) x)

/-- The initial integral pays for the surviving anchors and the
disjoint test Z. The other final anchors cost at most the clip times
their width. A separate estimate can be supplied for returned anchors. -/
theorem clipped_step (h : TransversePair F G) (a b : ℝ) {d l : ℝ}
    (nd : 0 ≤ d) (pl : 0 < l) {D H : ℝ → ℂ}
    (md : Measurable D) (ud : ∀ t, ‖D t‖ = 1) (mh : Measurable H) (uh : ∀ t, ‖H t‖ = 1)
    {E : ℝ → ℝ≥0∞} (me : Measurable E)
    {A X : Set ℝ} (ma : MeasurableSet A) (mx : MeasurableSet X)
    (padded : ∀ x ∈ A, ∀ t ∈ Icc 0 l, x + t ∈ X) {Q : ℝ → ℝ}
    (cost : ∀ t ∈ X, ‖D (carryX F G a b t) - H t * gridPhase (Q t)‖ₑ ≤ E t)
    {U V Z W R : Set ℝ} (dis : Disjoint Z A) (start : Z ∪ A ⊆ U)
    (finish : V ⊆ carryX F G a b '' A ∪ R ∪ W) :
    clippedValue D d l V + clippedValue H d l Z ≤
      clippedValue H d l U + ENNReal.ofReal d * volume W +
        (anchorFee F G a b d l A X Q E + clippedValue D d l R) := by
  have sub : A ⊆ X := by
    intro x hx
    simpa only [add_zero] using padded x hx 0 (left_mem_Icc.mpr pl.le)
  have pay := anchor_transport h a b nd pl md ud mh uh me ma mx sub padded cost
  have paid : clippedValue H d l Z + clippedValue H d l A ≤ clippedValue H d l U := by
    rw [clippedValue,clippedValue,← lintegral_union ma dis]
    exact lintegral_mono_set start
  have lost : clippedValue D d l W ≤ ENNReal.ofReal d * volume W := by
    rw [← setLIntegral_const]
    exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (clippedMean_bounds D _ nd x).2
  have bound : clippedValue D d l V ≤
      clippedValue D d l (carryX F G a b '' A) + clippedValue D d l R + clippedValue D d l W :=
    (lintegral_mono_set finish).trans
      ((lintegral_union_le ..).trans (add_le_add (lintegral_union_le ..) le_rfl))
  apply (add_le_add (bound.trans (add_le_add (add_le_add pay le_rfl) lost)) le_rfl).trans
  apply le_trans _ (add_le_add (add_le_add paid le_rfl) le_rfl)
  unfold anchorFee
  exact le_of_eq (by ac_rfl)

def leafCharacter {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L)
    (G : TransverseFlow w r) (γ a : ℝ) := flightCharacter P γ ∘ onLeaf G a

theorem leafCharacter_measurable {n : ℕ} {L : ℝ} {P : Packing (Fin n) L L} (hl : 0 ≤ L)
    (G : TransverseFlow w r) (γ a : ℝ) : Measurable (leafCharacter P G γ a) :=
  (measurable_flightCharacter hl γ).comp
    (measurable_id'.prodMk (G.continuous_trajectory a).measurable)

/-- Use the same physical comparison on the curved leaves as in
the packing residual. There is no phase extension across endpoints. -/
theorem FlightEstimate.on_leaves {n : ℕ} {L δ σ γ u t : ℝ} {P : Packing (Fin n) L L}
    {F : TransverseFlow (returnVelocity P δ) s} (h : TransversePair F G)
    {J : Set ℝ} {E : ℝ → ℝ≥0∞} (est : FlightEstimate F σ γ u t J E)
    {a b x : ℝ} (mem : crossingLabel G F a x ∈ J)
    (start : leafTime F G a (crossingLabel G F a x) ∈ Icc u t)
    (stop : leafTime F G b (crossingLabel G F a x) ∈ Icc u t)
    {q : Point → ℝ} (model : Prediction P δ σ γ q) :
    ‖leafCharacter P G γ b (carryX F G a b x) -
      leafCharacter P G γ a x * gridPhase (physicalTurns F G q a b x)‖ₑ ≤
      E (crossingLabel G F a x) := by
  have res := est _ mem _ start _ stop q model
  dsimp only at res
  rw [h.path_on_leaf,h.path_on_leaf,h.leaf_inverse] at res
  exact res

end SquarePacking.WastedSpace.SharpWaste.Gap
