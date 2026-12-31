module

public import SquarePacking.SquareCovering.Sharp.TraceCost
import Mathlib.Tactic.FieldSimp

/-! # Using the same affine multiplier for the full phase on every trace -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s r H R S B : ℝ}
  {d : TransportDirection} {v : Point → ℝ} {F : TransverseFlow v s} {D : ℝ → ℝ}

/-- Add the cost of changing characters to any affine trace estimate. At
radius M/e the additional error e times traceCost has integral at most 8ME
over all trace centers, including those on tile edges. -/
theorem full_trace (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (frame : UnitSquare) (b : ℂ) (z : Point) {I : Set ℝ}
    (hI : I ⊆ Icc (z.1 - R) (z.1 + R)) :
    (∫ x in I, ‖physicalPhase t L .vertical (x, z.2) - affinePhase frame b (x, z.2)‖) ≤
      (∫ x in I, affineError (complete t L) frame b (x, z.2)) + traceCost t L R z := by
  let J := Icc (z.1 - R) (z.1 + R)
  let row := fun x : ℝ => (x, z.2)
  have mr : Measurable row := measurable_id'.prodMk measurable_const
  have ie : IntegrableOn (affineError (complete t L) frame b ∘ row) I := by
    have sz : volume I ≠ ⊤ := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hI)
    apply (integrableOn_const (C := 1 + ‖b‖) sz).mono'
      ((model_error_measurable frame b).comp mr).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    rw [Function.comp_apply, affineError_eq, Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le ..).trans_eq (by rw [norm_rotatedPhase])
  have ig : IntegrableOn (phaseGap t L .vertical ∘ row) J := by
    apply (integrableOn_const (C := (1 + 2 * (localCount 1).toReal) + 1)
      measure_Icc_lt_top.ne).mono' ((gap_measurable ..).comp mr).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    rw [Function.comp_apply, phaseGap, Real.norm_of_nonneg (norm_nonneg _)]
    exact gap_bound c hl opt _ _
  have ii := ig.mono_set hI
  apply le_trans _ (add_le_add le_rfl (setIntegral_mono_set ig
    (ae_of_all _ fun _ => norm_nonneg _) (Filter.Eventually.of_forall hI)))
  change _ ≤ (∫ x in I, (affineError (complete t L) frame b ∘ row) x) + _
  rw [← integral_add ie ii]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (ie.add ii)
  refine ae_of_all _ fun x => ?_
  rw [Pi.add_apply, add_comm]
  exact norm_sub_le_norm_sub_add_norm_sub _ (character t L .vertical (row x)) _

theorem normalized_trace_cost (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    {M e : ℝ} (hm : 0 < M) (he : 0 < e) :
    Integrable (fun z => e * traceCost t L (M / e) z) ∧
      (∫ z, e * traceCost t L (M / e) z) ≤ 8 * M * (n - L ^ 2 : ℝ) := by
  obtain ⟨ii, cost⟩ := trace_mass c hl opt (div_pos hm he)
  refine ⟨ii.const_mul e, ?_⟩
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left cost he.le).trans_eq
  field_simp

end SquarePacking.SquareCovering.Sharp
