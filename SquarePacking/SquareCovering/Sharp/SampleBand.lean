module

public import SquarePacking.SquareCovering.Sharp.SpanSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Direct comparison on the union of the two sign groups -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Spans
open scoped Interval

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s r a p H K W B : ℝ}
    {F : TransverseFlow (TransportDirection.horizontal.sectionVelocity (speed t L δ)) s}
    {D : ℝ → ℝ} {I : Finset ℤ} {ends : Bool → ℝ} {S : Set ℝ} {right : Bool}
    {w : ℝ → ℝ} {J Δ T η A ε σ ρ : ℝ}
variable (data : SpanSample F r D ends I a p H K W B S w J Δ T η A ε σ ρ)
variable {M e α β : ℝ} {loss : ℝ≥0∞}

/-- Flatness is a pointwise condition on either launch, independent of the span. -/
def FlatOn (F : TransverseFlow (TransportDirection.horizontal.sectionVelocity
    (speed t L δ)) s) (a p : ℝ) (S : Set ℝ) (M e α : ℝ) :=
  ∀ y ∈ S, ∀ z, |z - y| = p ∨ z = y → ∀ u ∈ Icc (-10) (L + 10),
    horizontalFlat (complete t L) M e α (u, move F a u z)

include data in
theorem SpanSample.joint (j : Bool) {U : Set ℝ} (mi : MeasurableSet U)
    (sub : U ⊆ Icc (-10) (L + 10)) (flat : FlatOn F a p S M e α)
    (test : PairLimit (fun z => ‖vector t L δ z‖)
      (fun z => ‖vector t L δ z‖ ∈ Icc (3 * α * e) K ∧ horizontalFlat (complete t L) M e α z)
      (3 / e ^ 2) loss)
    (step : p ≤ 1 / e ^ 2) (cut : 3 * α * e ≤ β) (nb : 0 ≤ β) :
    pairMass U S (travel F a id) (travel F a (partner (column t L δ a) j p)) (jointPart β) ≤
      2 * ENNReal.ofReal (1 + 4 * H) * loss := by
  let Y := partner (column t L δ a) j p
  let g := fun z => ‖vector t L δ z‖
  let Z := {z | β ≤ travel F a id z ∧ 2 * β ≤ travel F a Y z}
  have first := launch_id data.line.measurable p
  have second := data.launch j
  have mz : MeasurableSet Z :=
    (measurableSet_le measurable_const (data.angle first)).inter
      (measurableSet_le measurable_const (data.angle second))
  have mg : Measurable g := (vector_continuous t L data.hp data.hs).norm.measurable
  have est := push_pair (A := Z) (@test) mg
    (flight_measurable data.cv first.measurable) (flight_measurable data.cv second.measurable)
    (data.marginal first mi sub) (data.marginal second mi sub) (MeasurePreserving.id _)
    (flight_injective F a) (by
      filter_upwards [ae_restrict_mem mz, ae_restrict_of_ae (path_mem mi data.line.measurable)]
        with z hz h
      have hv := sub h.1
      exact ⟨⟨⟨cut.trans hz.1, (data.peak first h.2 hv).2⟩, flat _ h.2 _ (.inr rfl) _ hv⟩,
        ⟨⟨cut.trans ((show β ≤ 2 * β by linarith).trans hz.2), (data.peak second h.2 hv).2⟩,
          flat _ h.2 _ (second.step _ h.2) _ hv⟩, rfl, (data.distance j h.2 hv).trans
            (by linarith only [step, show 3 / e ^ 2 = 3 * (1 / e ^ 2) by ring])⟩)
  rw [← lintegral_indicator mz] at est
  apply le_trans _ est
  apply lintegral_mono
  intro z
  change ENNReal.ofReal (jointPart β (travel F a id z) (travel F a Y z)) ≤ _
  by_cases h : z ∈ Z
  · rw [indicator_of_mem h, jointPart, ite_eq_left (And.intro h.1 h.2)]
    exact le_rfl
  rw [indicator_of_notMem h, jointPart,
    ite_eq_right (show ¬(β ≤ travel F a id z ∧ 2 * β ≤ travel F a Y z) from h), ENNReal.ofReal_zero]

end SquarePacking.SquareCovering.Sharp
