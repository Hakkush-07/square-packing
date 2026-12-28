module

public import SquarePacking.WastedSpace.SharpWaste.Gap.PhaseFlight
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-! # One waste allowance for the phase errors of a family of flights -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real FourAngles

variable {n : ℕ} {L x a γ p δ σ : ℝ} {P : Packing (Fin n) L L}

variable {ι : Type*}

theorem region_sum {Ω : Set Point} (mo : MeasurableSet Ω) {K : ℝ} (I : Finset ι)
    (D : ι → Set Point) (md : ∀ i ∈ I, MeasurableSet (D i))
    (sub : ∀ i ∈ I, D i ⊆ Ω)
    (count : ∀ z, (∑ i ∈ I, (D i).indicator (fun _ => (1 : ℝ)) z) ≤ K)
    {w : Point → ℝ≥0∞} (mw : Measurable w) :
    (∑ i ∈ I, ∫⁻ z in D i, w z) ≤ ENNReal.ofReal K * ∫⁻ z in Ω, w z := by
  have eq : (∑ i ∈ I, ∫⁻ z in D i, w z) =
      ∫⁻ z, ∑ i ∈ I, (D i).indicator w z := by
    rw [lintegral_finsetSum I (fun i hi => mw.indicator (md i hi))]
    exact Finset.sum_congr rfl fun i hi => (lintegral_indicator (md i hi) w).symm
  rw [eq,← lintegral_indicator mo,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  apply le_trans _ (mul_le_mul_left (ENNReal.ofReal_le_ofReal (count z)) _)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _),
    Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  by_cases mem : z ∈ D i
  · simp [mem,sub i hi mem]
  simp [mem]

/-- There is no charge for the number of predictions, the duration of
a flight or the number of regions. The two overlap bounds cover the
swept domain and the uncovered part of the padded domain, respectively. -/
theorem phase_family :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L δ σ γ K : ℝ} {P : Packing (Fin n) L L},
    0 ≤ L → 0 < δ → δ ≤ slopeCutoffAngle → PhaseAngles P δ σ γ →
    ∀ (I : Finset ι) {s l r : ι → ℝ} (F : ∀ i, TransverseFlow (returnVelocity P δ) (s i))
      (G : ι → Set ℝ) (D U : ι → Set Point),
    (∀ i ∈ I, FlightRegion (F i) (l i) (r i) (G i) (D i) (U i)) →
    (∀ i ∈ I, D i ⊆ rect L L) → (∀ i ∈ I, U i ⊆ sectionHoles P.pinwheelCompletion .vertical) →
    (∀ z, (∑ i ∈ I, (D i).indicator (fun _ => (1 : ℝ)) z) ≤ K) →
    (∀ z, (∑ i ∈ I, (U i).indicator (fun _ => (1 : ℝ)) z) ≤ K) →
    ∃ E : ι → ℝ → ℝ≥0∞,
      (∀ i ∈ I, Measurable (E i) ∧ FlightEstimate (F i) σ γ (l i) (r i) (G i) (E i)) ∧
      (∑ i ∈ I, ∫⁻ y, E i y) ≤ ENNReal.ofReal (C * K * P.waste) := by
  obtain ⟨A,fa,flight⟩ := phase_flight
  obtain ⟨B,pb,area⟩ := source_area
  refine ⟨A.toReal + 2 * π * (2 * B),by positivity,?_⟩
  intro n L δ σ γ K P hl hp hs shape I s l r F G D U regions board holes count pads
  choose! E me yes price using fun i hi => flight hl hp hs shape (F i) (regions i hi)
  refine ⟨E,fun i hi => ⟨me i hi,yes i hi⟩,?_⟩
  let V := (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ
  have mv : MeasurableSet V :=
    (MeasurableSet.iUnion fun i => (P.pinwheelCompletion i).isClosed_closedTile.measurableSet).compl
  have cu := region_sum mv I U (fun i hi => (regions i hi).2.2.1) holes pads
    (w := fun _ => 1) measurable_const
  simp only [setLIntegral_const,one_mul,show volume V = _ from
    P.volume_pinwheelCompletion_uncovered hl] at cu
  have cd := region_sum (measurableSet_Icc.prod measurableSet_Icc) I D
    (fun i hi => (regions i hi).2.1) board count
      (sourceError_measurable hl hp hs shape).ennreal_ofReal
  have total := cd.trans (mul_le_mul_right (area P hl hp hs shape) _)
  apply (Finset.sum_le_sum price).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
  apply (add_le_add (mul_le_mul_right cu _)
    (mul_le_mul_right (mul_le_mul_right total _) _)).trans
  have nk : 0 ≤ K := (Finset.sum_nonneg (fun i _ =>
    indicator_nonneg (s := D i) (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) 0)).trans (count 0)
  have nw := P.waste_nonneg hl hl
  rw [show (A.toReal + 2 * π * (2 * B)) * K * P.waste =
      A.toReal * (K * P.waste) + 2 * π * (2 * (K * (B * P.waste))) by ring,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [ENNReal.ofReal_mul (show 0 ≤ A.toReal from ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul nk,ENNReal.ofReal_mul (show 0 ≤ 2 * π by positivity),
    ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num),ENNReal.ofReal_toReal fa,
    ENNReal.ofReal_ofNat,le_refl]

end SquarePacking.WastedSpace.SharpWaste.Gap
