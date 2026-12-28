module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MissingVariation
public import SquarePacking.WastedSpace.SharpWaste.Gap.PhaseSample
import Mathlib.Tactic.Linarith

/-! # A single drift estimate across all missing strips on the measured grid -/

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


open scoped Interval

theorem OffEnd.extend {w : Point → ℝ} {G : TransverseFlow w s} {X Y W : Set ℝ} {a : ℝ}
    {cost : ℝ≥0∞} (off : OffEnd P G δ σ a Y cost) (sub : X ⊆ Y ∪ W) :
    OffEnd P G δ σ a X (cost + volume W) := by
  obtain ⟨U,mu,small,read⟩ := off
  refine ⟨U ∪ toMeasurable volume W,mu.union (measurableSet_toMeasurable ..),
    (measure_union_le ..).trans (add_le_add small (measure_toMeasurable ..).le),?_⟩
  intro z hz out
  exact read z ((sub hz).resolve_right (fun hw => out (.inr (subset_toMeasurable _ _ hw))))
    (fun hu => out (.inl hu))

namespace BandMesh

/-- Off windows pay the mask at the two ends. To include a deleted
interval one may pay its selected width W at the entering end instead.
Neither the interior term nor this endpoint estimate uses the gap duration. -/
theorem missing_drift {β sign h' θ ε c C w : ℝ}
    (pair : TransversePair (f true).flow (f false).flow)
    (str : StripControl P (f false).flow x y sign h' θ ε)
    (thin : Thin Msh.gaps Msh.gapStart Msh.gapEnd x h' θ)
    (shape : PhaseAngles P δ σ β) (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle)
    (ne : 0 ≤ ε) (size : |β| * x ^ 6 ≤ 2 * c) (nh : 0 ≤ h') (pw : 0 < w)
    (off : Msh.OffReadings σ) {U X W : ℕ → Set ℝ}
    (ma : ∀ i ∈ Msh.gaps, MeasurableSet (U i)) (mx : ∀ i ∈ Msh.gaps, MeasurableSet (X i))
    (padded : ∀ i ∈ Msh.gaps, ∀ u ∈ U i, ∀ t ∈ Icc 0 w, u + t ∈ X i)
    (start : ∀ i ∈ Msh.gaps, X i ⊆ Msh.offSection i ∪ W i)
    (stop : ∀ i ∈ Msh.gaps, carryX (f true).flow (f false).flow (Msh.labelsAt i)
      (Msh.labelsAt (i + 1)) '' X i ⊆ Msh.offSection (i + 1))
    (paths : ∀ i ∈ Msh.gaps, ∀ z, leafX (f true).flow (f false).flow (Msh.labelsAt i) z ∈ X i →
      ∀ t ∈ uIoc (leafTime (f true).flow (f false).flow (Msh.labelsAt i) z)
        (leafTime (f true).flow (f false).flow (Msh.labelsAt (i + 1)) z),
        ‖((f true).flow.sectionPath z t).swap‖ ≤ C ∧
          sign * ((f true).flow.position t z - y) ≤ h' * x ^ 12)
    {err : ℝ≥0∞}
    (masks : (∑ _i ∈ Msh.gaps, (2 * ENNReal.ofReal τ + 2 * ENNReal.ofReal τ)) ≤ err) :
    (∑ i ∈ Msh.gaps, ∫⁻ u in U i, meanTurn (physicalTurns (f true).flow (f false).flow
      (phaseSource P β δ) (Msh.labelsAt i) (Msh.labelsAt (i + 1))) (offsetPairs w) u) ≤
      driftPrice (returnVelocity P δ) Msh.gaps U X w (4 * |β|) (48 * |β| ^ 2 * σ)
        (ENNReal.ofReal (10 * c * ε * x ^ 12))
        (ENNReal.ofReal (80 * |β| ^ 3) * (err + ∑ i ∈ Msh.gaps, volume (W i))) := by
  let := pair_probability pw
  have idx (i) (hi : i ∈ Msh.gaps) := Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1
  have cost := Msh.missing_variation str thin shape hl hs ne size C
  have cmp := gap_drift pair shape hl hs (separated_chain Msh.ordered Msh.gaps)
    (offsetPairs w) (offset_support pw) ma mx padded (Msh.missing_measurable sign h' C)
    (fun i hi z hz t ht => Msh.missing_cover pair nh hi z t ht (paths i hi z hz t ht).1
      (paths i hi z hz t ht).2) cost
    (e := fun i => 2 * ENNReal.ofReal τ + volume (W i)) (f := fun _ => 2 * ENNReal.ofReal τ)
    (fun i hi => (off i (idx i hi).le).extend (start i hi)) (by
      intro i hi
      obtain ⟨Y,my,small,read⟩ := off (i + 1) (idx i hi)
      exact ⟨Y,my,small,fun _ hz => read _ (stop i hi hz)⟩)
  apply cmp.trans
  unfold driftPrice
  apply mul_le_mul_right
  apply add_le_add _ le_rfl
  apply add_le_add le_rfl
  apply add_le_add _ le_rfl
  apply mul_le_mul_right
  apply le_trans _ (add_le_add masks le_rfl)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => le_of_eq (add_right_comm ..)

end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
