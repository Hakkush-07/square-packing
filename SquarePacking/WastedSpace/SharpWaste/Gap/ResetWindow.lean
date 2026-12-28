module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TurnBudget
import Mathlib.Tactic.Linarith

/-! # Summed variation of an interval history under two offsets -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

def edgeZone (I : Set ℝ) (l : ℝ) :=
  Icc (sInf I - l) (sInf I) ∪ Icc (sSup I - l) (sSup I)

theorem edge_hit {I : Set ℝ} {l u v x : ℝ} (hi : OrdConnected I)
    (lo : BddBelow I) (up : BddAbove I)
    (hu : u ∈ Icc 0 l) (hv : v ∈ Icc 0 l) (hit : x + u ∈ I) (out : x + v ∉ I) :
    x ∈ edgeZone I l := by
  have b := le_csSup up hit
  by_cases h : x ≤ sInf I
  · exact Or.inl ⟨by linarith [hu.2,csInf_le lo hit],h⟩
  have near : sSup I - l ≤ x := by
    by_contra! hh
    obtain ⟨p,hp,hpx⟩ := exists_lt_of_csInf_lt (show I.Nonempty from ⟨_,hit⟩) (lt_of_not_ge h)
    obtain ⟨q,hq,hqx⟩ := exists_lt_of_lt_csSup (show I.Nonempty from ⟨_,hit⟩)
      (show x + l < sSup I by linarith)
    exact out (hi.out hp hq ⟨by linarith [hv.1],by linarith [hv.2]⟩)
  exact Or.inr ⟨near,by linarith [hu.1]⟩

theorem edgeZone_volume (I : Set ℝ) {l : ℝ} (hl : 0 ≤ l) :
    volume (edgeZone I l) ≤ ENNReal.ofReal (2 * l) := by
  refine (measure_union_le _ _).trans ?_
  rw [Real.volume_Icc,Real.volume_Icc,sub_sub_cancel,sub_sub_cancel,
    ← ENNReal.ofReal_add hl hl,two_mul]

private theorem edge_bound {I : Set ℝ} {l u v x d : ℝ} (hi : OrdConnected I)
    (lo : BddBelow I) (up : BddAbove I) (hu : u ∈ Icc 0 l) (hv : v ∈ Icc 0 l) :
    ENNReal.ofReal |d * I.indicator (fun _ => (1 : ℝ)) (x + u) -
                    d * I.indicator (fun _ => (1 : ℝ)) (x + v)| ≤
      (edgeZone I l).indicator (fun _ => ENNReal.ofReal |d|) x := by
  by_cases a : x + u ∈ I <;> by_cases b : x + v ∈ I
  · simp [a,b]
  · simp [a,b,edge_hit hi lo up hu hv a b]
  · simp [a,b,edge_hit hi lo up hv hu b a]
  · simp [a,b]

/-- Arbitrary resets. The cost only depends on the sum of absolute durations
and window width. The selection of anchors is unrestricted. -/
theorem reset_window {ι : Type*} (s : Finset ι) (I : ι → Set ℝ)
    (hi : ∀ i ∈ s, OrdConnected (I i)) (lo : ∀ i ∈ s, BddBelow (I i))
    (up : ∀ i ∈ s, BddAbove (I i)) (d : ι → ℝ)
    {l : ℝ} (hl : 0 ≤ l) (Z : Set ℝ)
    (μ : Measure Point) [IsProbabilityMeasure μ]
    (support : ∀ᵐ z ∂μ, z ∈ Icc (0 : ℝ) l ×ˢ Icc (0 : ℝ) l) :
    let H := fun y => ∑ i ∈ s, d i * (I i).indicator (fun _ => (1 : ℝ)) y
    (∫⁻ x in Z, meanTurn H μ x) ≤ ENNReal.ofReal ((∑ i ∈ s, |d i|) * (2 * l)) := by
  intro H
  unfold meanTurn
  let E (i : ι) : ℝ → ℝ≥0∞ := (edgeZone (I i) l).indicator (fun _ => ENNReal.ofReal |d i|)
  have m (i : ι) : MeasurableSet (edgeZone (I i) l) := measurableSet_Icc.union measurableSet_Icc
  have front (x : ℝ) : (∫⁻ z, ENNReal.ofReal |H (x + z.1) - H (x + z.2)| ∂μ) ≤
      ∑ i ∈ s, E i x := by
    have h := lintegral_mono_ae
      (f := fun z : Point => ENNReal.ofReal |H (x + z.1) - H (x + z.2)|)
      (g := fun _ => ∑ i ∈ s, E i x) (μ := μ) (support.mono (by
        intro z hz
        dsimp only [H]
        rw [← Finset.sum_sub_distrib]
        apply (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _]
        exact Finset.sum_le_sum fun i h => edge_bound (hi i h) (lo i h) (up i h) hz.1 hz.2))
    simpa only [lintegral_const,measure_univ,mul_one] using h
  refine (lintegral_mono (μ := volume.restrict Z) front).trans ?_
  rw [lintegral_finsetSum s (f := E) (fun i _ => measurable_const.indicator (m i)),
      Finset.sum_mul,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (by positivity))]
  apply Finset.sum_le_sum
  intro i _
  apply le_trans (b := ∫⁻ x, E i x) (by simpa only [Measure.restrict_univ] using
    (lintegral_mono_set (f := E i) (μ := volume) (subset_univ Z)))
  unfold E
  rw [lintegral_indicator (m i),setLIntegral_const,ENNReal.ofReal_mul (abs_nonneg _)]
  exact mul_le_mul_right (edgeZone_volume _ hl) _

end SquarePacking.WastedSpace.SharpWaste.Gap
