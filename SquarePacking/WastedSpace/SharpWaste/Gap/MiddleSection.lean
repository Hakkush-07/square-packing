module

public import SquarePacking.WastedSpace.SharpWaste.Gap.PatchOverlap
import Mathlib.Tactic.Linarith

/-! # Starting the trace at an admissible interior section -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

variable {ι : Type*} {n : ℕ} {L γ d : ℝ} {P : Packing (Fin n) L L}

/-- The test heights G can omit exceptional traces or be restricted to
the middle third. Only their remaining total length is used. -/
theorem middle_section {a b l u : ℝ} {g : Point → ℝ} {G : Set ℝ}
    (ig : IntegrableOn g (Icc a b ×ˢ Icc l u)) (nn : ∀ z, 0 ≤ g z)
    (pd : 0 < d) (sub : G ⊆ Icc l u) (size : d ≤ volume.real G) :
    ∃ y ∈ G, d * (∫ x in Icc a b, g (x, y)) ≤ ∫ z in Icc a b ×ˢ Icc l u, g z := by
  have prod : (volume : Measure Point).restrict (Icc a b ×ˢ Icc l u) =
      (volume.restrict (Icc a b)).prod (volume.restrict (Icc l u)) := by
    rw [Measure.volume_eq_prod,Measure.prod_restrict]
  rw [IntegrableOn,prod] at ig
  let f := fun y => ∫ x in Icc a b, g (x, y)
  have ii : IntegrableOn f (Icc l u) := ig.integral_prod_right
  have fn : ∀ y, 0 ≤ f y := fun _ => integral_nonneg fun _ => nn _
  have fin := measure_ne_top_of_subset sub (measure_Icc_lt_top (μ := volume)).ne
  have pos := pd.trans_le size
  obtain ⟨y,hy,ok⟩ := exists_le_setAverage ((measureReal_ne_zero_iff fin).mp pos.ne') fin
    (ii.mono_set sub)
  rw [setAverage_eq,smul_eq_mul,← div_eq_inv_mul,le_div_iff₀ pos,mul_comm] at ok
  rw [prod,integral_prod_symm _ ig]
  exact ⟨y,hy,((mul_le_mul_of_nonneg_right size (fn y)).trans ok).trans
    (setIntegral_mono_set ii (ae_of_all _ fn) (Filter.Eventually.of_forall sub))⟩

/-- Keep the phases obtained in (14). The same lower bound on the
available height converts the summed area error to a length error. -/
theorem middle_sections (I : Finset ι) (a b l u : ι → ℝ) (G : ι → Set ℝ)
    (pd : 0 < d) (sub : ∀ i ∈ I, G i ⊆ Icc (l i) (u i))
    (size : ∀ i ∈ I, d ≤ volume.real (G i))
    {w : ι → ℂ} {price : ℝ}
    (cost : (∑ i ∈ I, ∫ z in Icc (a i) (b i) ×ˢ Icc (l i) (u i),
      affineError P.tile (highFrame γ) (w i) z) ≤ price) :
    ∃ y : ι → ℝ, (∀ i ∈ I, y i ∈ G i) ∧
      d * (∑ i ∈ I, ∫ x in Icc (a i) (b i), affineError P.tile (highFrame γ) (w i) (x, y i)) ≤
        price := by
  have integrable (i) : IntegrableOn (affineError P.tile (highFrame γ) (w i))
      (Icc (a i) (b i) ×ˢ Icc (l i) (u i)) := by
    apply (integrableOn_const (C := 1 + ‖w i‖)
      (isCompact_Icc.prod isCompact_Icc).measure_ne_top).mono'
      (measurable_affineError P.disjoint _ _).aestronglyMeasurable
    refine ae_of_all _ fun z => ?_
    rw [affineError_eq,Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le ..).trans_eq (by rw [norm_rotatedPhase])
  choose! y hy trace using fun i hi => middle_section (integrable i) (fun _ => norm_nonneg _)
    pd (sub i hi) (size i hi)
  refine ⟨y,hy,?_⟩
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum trace).trans cost

end SquarePacking.WastedSpace.SharpWaste.Gap
