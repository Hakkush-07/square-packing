module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightLower
public import SquarePacking.WastedSpace.SharpWaste.Gap.Landing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A label projection bound with one distortion charge
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

variable {v : Point → ℝ} {s : ℝ} (F : TransverseFlow v s)

/-- Each interval may be sampled at its own time. At a label in the
union use one section Jacobian and pay the whole-line distortion once.
No multiplicity or disjointness assumption is required. -/
theorem section_union (hv : ContDiff ℝ 1 v) {ι : Type} (S : Finset ι)
    (t : ι → ℝ) (I : ι → Set ℝ) (mi : ∀ i, MeasurableSet (I i)) :
    volume (⋃ i ∈ S, F.position (t i) ⁻¹' I i) ≤
      (∑ i ∈ S, volume (I i)) + ∫⁻ u, lineFlux v u := by
  let X := ⋃ i ∈ S, F.position (t i) ⁻¹' I i
  let g := fun i => (I i).indicator fun _ => (1 : ℝ≥0∞)
  let f := fun i b => ENNReal.ofReal (F.jacobian (t i) b) * g i (F.position (t i) b)
  have pos (i) : Measurable (F.position (t i)) :=
    (F.continuous_position.comp (continuous_const.prodMk continuous_id')).measurable
  have mx : MeasurableSet X :=
    S.finite_toSet.measurableSet_biUnion fun i _ => (mi i).preimage (pos i)
  have mf (i) : Measurable (f i) :=
    ((F.continuous_jacobian hv).measurable.comp
      (measurable_const.prodMk measurable_id')).ennreal_ofReal.mul
        ((measurable_const.indicator (mi i)).comp (pos i))
  have mass (i) : (∫⁻ b, f i b) = volume (I i) := by
    unfold f
    rw [F.lintegral_section hv (t i) (g i)]
    unfold g
    rw [lintegral_indicator (mi i),setLIntegral_const,one_mul]
  obtain ⟨ml,eq⟩ := label_flux F hv
  have bill : (∫⁻ b, (∑ i ∈ S, f i b) + labelFlux F b) =
      (∑ i ∈ S, volume (I i)) + ∫⁻ u, lineFlux v u := by
    rw [lintegral_add_right _ ml,lintegral_finsetSum S (fun i _ => mf i),eq]
    simp only [mass]
  have lhs : volume X = ∫⁻ b, X.indicator (fun _ => (1 : ℝ≥0∞)) b := by
    rw [lintegral_indicator mx,setLIntegral_const,one_mul]
  rw [lhs,← bill]
  apply lintegral_mono
  intro b
  by_cases hit : b ∈ X
  · rw [indicator_of_mem hit]
    obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp hit
    have h : ENNReal.ofReal (F.jacobian (t i) b) ≤ ∑ j ∈ S, f j b := by
      apply le_trans _ (Finset.single_le_sum (f := fun j => f j b) (fun _ _ => zero_le) hi)
      simp [f,g,show F.position (t i) b ∈ I i from mem]
    apply le_trans _ (add_le_add h ((distortion_le F hv (t i) b).trans
      (setLIntegral_le_lintegral ..)))
    unfold distortion
    rw [← ENNReal.ofReal_add (F.jacobian_pos ..).le (abs_nonneg _),ENNReal.one_le_ofReal]
    linarith [neg_le_abs (F.jacobian (t i) b - 1)]
  rw [indicator_of_notMem hit]
  exact zero_le

/-- Project a finite family of boxes, including any chosen margin
in their radii. The coefficient of the flux is one for the union. -/
theorem projected_boxes (hv : ContDiff ℝ 1 v) (speed : ∀ z, |v z| ≤ 1)
    {ι : Type} (S : Finset ι) (a t R : ι → ℝ) :
    ∃ X : Set ℝ, MeasurableSet X ∧
      volume X ≤ (∑ i ∈ S, ENNReal.ofReal (4 * R i)) + (∫⁻ u, lineFlux v u) ∧
      ∀ i ∈ S, ∀ z : Point, |z.1 - a i| ≤ R i → |z.2 - t i| ≤ R i → F.label z ∈ X := by
  let I := fun i => Icc (a i - 2 * R i) (a i + 2 * R i)
  have m (i) : MeasurableSet (F.position (t i) ⁻¹' I i) :=
    measurableSet_Icc.preimage
      (F.continuous_position.comp (continuous_const.prodMk continuous_id')).measurable
  refine ⟨_,S.finite_toSet.measurableSet_biUnion (fun i _ => m i),?_,?_⟩
  · apply (section_union F hv S t I (fun _ => measurableSet_Icc)).trans
    refine add_le_add (Finset.sum_le_sum fun i _ => ?_) le_rfl
    unfold I
    rw [volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  intro i hi z hx ht
  have tr := travel F zero_le_one speed z.2 z.1 (t i - z.2)
  rw [one_mul,abs_sub_comm (t i),add_sub_cancel,move] at tr
  have b := (abs_sub_le (F.position (t i) (F.label z)) z.1 (a i)).trans
    (add_le_add (tr.trans ht) hx)
  obtain ⟨lo,up⟩ := abs_le.mp b
  refine mem_iUnion₂.mpr ⟨i,hi,?_⟩
  change F.position (t i) (F.label z) ∈ I i
  exact ⟨by linarith,by linarith⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
