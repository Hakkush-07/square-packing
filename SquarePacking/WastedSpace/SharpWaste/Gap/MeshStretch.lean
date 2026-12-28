module

public import SquarePacking.WastedSpace.SharpWaste.Gap.SectionStretch
public import SquarePacking.WastedSpace.SharpWaste.Gap.MissingDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Distortion on whole physical sections from the two observed high widths -/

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


/-- Outside the two observed high intervals the low-angle cap works,
apart from the common off-reading exception. -/
def sectionAllowance (L H τ p σ : ℝ) :=
  ENNReal.ofReal ((3 * σ) ^ 2) * ENNReal.ofReal L +
    ENNReal.ofReal ((4 * p) ^ 2) *
      (2 * ENNReal.ofReal τ + 2 * (ENNReal.ofReal (τ + H) + ENNReal.ofReal τ))

namespace BandMesh

theorem reading_energy {β : ℝ} (eq : |β| = p) (shape : PhaseAngles P δ σ β)
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (off : Msh.OffReadings σ)
    (i : ℕ) (hi : i ≤ Msh.nodes.m) :
    (∫⁻ z in Icc 0 L, slopeSquare (f false).flow (Msh.labelsAt i) z) ≤
      sectionAllowance L H τ p σ := by
  let A := Msh.intervals i
  let G := (f false).flow
  let c := Msh.labelsAt i
  have width (j) : volume (A.run j) ≤ ENNReal.ofReal (τ + H) + ENNReal.ofReal τ :=
    ((Msh.matched i hi).1 j).1.trans
      (add_le_add (ENNReal.ofReal_le_ofReal (((Msh.retained i).2.2.1 j).2)) le_rfl)
  obtain ⟨U,mu,cu,slow⟩ := off i hi
  let Y := U ∪ (A.run false ∪ A.run true)
  have my : MeasurableSet Y :=
    mu.union ((A.interval false).measurableSet.union (A.interval true).measurableSet)
  have size : volume Y ≤ 2 * ENNReal.ofReal τ +
        2 * (ENNReal.ofReal (τ + H) + ENNReal.ofReal τ) := by
    rw [two_mul (ENNReal.ofReal (τ + H) + _)]
    exact (measure_union_le ..).trans
      (add_le_add cu ((measure_union_le ..).trans (add_le_add (width false) (width true))))
  let g := Y.indicator fun _ => ENNReal.ofReal ((4 * p) ^ 2)
  have fee : (∫⁻ z in Icc 0 L, g z) ≤ ENNReal.ofReal ((4 * p) ^ 2) *
      (2 * ENNReal.ofReal τ + 2 * (ENNReal.ofReal (τ + H) + ENNReal.ofReal τ)) := by
    apply (setLIntegral_le_lintegral _ _).trans
    unfold g
    rw [lintegral_indicator my,setLIntegral_const]
    exact mul_le_mul_right size _
  unfold sectionAllowance
  apply le_trans _ (add_le_add le_rfl fee)
  rw [show ENNReal.ofReal L = volume (Icc 0 L) by rw [volume_Icc,sub_zero],
    ← setLIntegral_const,← lintegral_add_left measurable_const]
  apply setLIntegral_mono' measurableSet_Icc
  intro z hz
  change ENNReal.ofReal ((capVelocity P.pinwheelCompletion δ (onLeaf G c z)) ^ 2) ≤ _
  by_cases hit : z ∈ Y
  · apply le_trans _ le_add_self
    unfold g
    rw [indicator_of_mem hit]
    have bound := shape.slow hl hs δ (.inl rfl) (onLeaf G c z)
    rw [eq] at bound
    exact ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (bound.trans (le_abs_self _)))
  apply le_trans _ le_self_add
  have bound := slow z ⟨hz,fun h => hit (.inr h)⟩ (fun h => hit (.inl h))
  exact ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (bound.trans (le_abs_self _)))

end BandMesh

/-- Arbitrary separated transitions of the measured grid. The wide
low region pays the square of its own slope, even when the padded sets
are as large as the entire section. -/
theorem BandMesh.stretch_budget {β : ℝ} (eq : |β| = p) (shape : PhaseAngles P δ σ β)
    (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle) (off : Msh.OffReadings σ)
    {I : Finset ℕ} {a b : ℕ → ℕ}
    (ord : SeparatedSteps I (Msh.labelsAt ∘ a) (Msh.labelsAt ∘ b))
    (first : ∀ i ∈ I, a i ≤ Msh.nodes.m) (last : ∀ i ∈ I, b i ≤ Msh.nodes.m)
    {X : ℕ → Set ℝ} (mx : ∀ i ∈ I, MeasurableSet (X i))
    (start : ∀ i ∈ I, X i ⊆ Icc 0 L)
    (stop : ∀ i ∈ I, carryX (f true).flow (f false).flow (Msh.labelsAt (a i))
      (Msh.labelsAt (b i)) '' X i ⊆ Icc 0 L) :
    (∑ i ∈ I, ∫⁻ z in X i, carryDistortion (f true).flow (f false).flow
      (Msh.labelsAt (a i)) (Msh.labelsAt (b i)) z) ≤
      I.card * (2 * sectionAllowance L H τ p σ) + ∫⁻ t, lineFlux (returnVelocity P δ) t := by
  have hp := (shape.1.trans_le shape.2.1).trans_le shape.single.1
  have pair := matched_transverse f hl hp hs false
  have fee := Msh.reading_energy eq shape hl hs off
  apply le_trans _ (add_le_add le_rfl (pair.leaf_flux_sum ord))
  rw [← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  apply (stretch_section pair _ _ (mx i hi)).trans
  rw [two_mul]
  exact add_le_add (add_le_add
    ((lintegral_mono_set (start i hi)).trans (fee _ (first i hi)))
    ((lintegral_mono_set (stop i hi)).trans (fee _ (last i hi)))) le_rfl

end SquarePacking.WastedSpace.SharpWaste.Gap
