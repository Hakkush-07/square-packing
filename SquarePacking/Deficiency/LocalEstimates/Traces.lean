module

public import SquarePacking.Deficiency.LocalEstimates.Columns
public import SquarePacking.Deficiency.LocalEstimates.Sections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Signed traces on arbitrary sets of heights

Choose the exceptional set before selecting the horizontal strips.
Its intersection with any set of heights of total length O(R) has
area O(E/d² + R²). Both terms are smaller than RX.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.LocalEstimates

open SquarePacking.WastedSpace.SharpWaste
open SquarePacking.WastedSpace.SharpWaste.Spans

private theorem restricted_area {S : Set Point} {B : ℝ≥0∞}
    (ms : MeasurableSet S) (width : ∀ t, volume {x | (x, t) ∈ S} ≤ B)
    {J : Set ℝ} (mj : MeasurableSet J) :
    volume (S ∩ Prod.snd ⁻¹' J) ≤ B * volume J := by
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (ms.inter (measurable_snd mj)),
    ← setLIntegral_const, ← lintegral_indicator mj]
  apply lintegral_mono
  intro t
  change volume ((fun x => (x, t)) ⁻¹' (S ∩ Prod.snd ⁻¹' J)) ≤ _
  by_cases ht : t ∈ J
  · rw [indicator_of_mem ht]
    apply le_trans (measure_mono ?_) (width t)
    exact fun _ h => h.1
  have empty : (fun x => (x, t)) ⁻¹' (S ∩ Prod.snd ⁻¹' J) = ∅ :=
    eq_empty_of_forall_notMem fun _ h => ht h.2
  rw [empty, measure_empty]
  exact bot_le

/-- No flatness assumption remains. Use the signed reading at the
center and choose a unit constant separately for each physical trace. -/
theorem signed_lines {α : ℝ} (pa : 0 < α) (sa : α ≤ 1 / 4) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
    ∀ {E e δ : ℝ}, P.waste ≤ E → 0 < e → e ≤ 1 → 1 ≤ E * e →
    e ≤ δ / 2 → δ ≤ slopeCutoffAngle →
    ∀ dir : TransportDirection, let tile := P.pinwheelCompletion
    let d := e ^ 2
    ∃ S : Set Point, MeasurableSet S ∧
      (∀ J : Set ℝ, MeasurableSet J →
        volume (S ∩ Prod.snd ⁻¹' J) ≤ ENNReal.ofReal (C * E / d ^ 2) +
          ENNReal.ofReal (C * E / e) * volume J) ∧
      ∀ z ∈ rect L L, z ∉ S → ∀ {K : ℝ}, (K + α) * d ≤ δ / 2 → (K + α) ^ 2 * d ≤ α →
        ‖capField tile δ (dir.physical z.swap)‖ ∈ Icc (3 * α * d) (K * d) →
        ∃ c : ℂ, ‖c‖ = 1 ∧
          d * (∫ y in rowSpan z.2 (1 / d),
            sectionError (phaseSection tile dir z.1) c
              (reading tile δ dir z.swap) y) ≤ (1 + 12 * Real.pi) * α := by
  obtain ⟨A, B, ha, hb, flat⟩ := flat_sections (M := 10) (by norm_num) pa
  obtain ⟨T, ht, traces⟩ := axis_traces (M := 10) le_rfl pa sa
  let C := T + (A + B)
  have pc : 0 < C := by unfold C; positivity
  refine ⟨C, pc, ?_⟩
  intro n L P hl E e δ he pe se large cut hs dir tile d
  have nw := P.waste_nonneg hl hl
  have ne := nw.trans he
  have hp : 0 < δ := by linarith
  have cap : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  obtain ⟨U, Y, _, size, bound, good⟩ := flat P hl he pe se large cut hs (across dir)
  obtain ⟨Z, mz, cost, model⟩ := traces P hl (sq_pos_of_pos pe) (pow_le_one₀ pe.le se) hp cap dir
  refine ⟨Z ∪ Y, mz.union bound.measurable, ?_, ?_⟩
  · intro J mj
    have width (t) : volume {x | (x, t) ∈ Y} ≤ ENNReal.ofReal (C * E / e) := by
      apply (bound.width t).trans
      apply (add_le_add size le_rfl).trans
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have eb : B * E ≤ B * E / e := le_div_self (by positivity) pe se
      unfold C
      rw [add_mul, add_mul, add_div, add_div]
      exact (add_le_add le_rfl eb).trans (le_add_of_nonneg_left (by positivity))
    rw [union_inter_distrib_right]
    apply (measure_union_le ..).trans
    refine add_le_add ((measure_mono inter_subset_left).trans (cost.trans ?_))
      (restricted_area bound.measurable width mj)
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (mul_le_mul (by unfold C; linarith) he nw pc.le) (sq_nonneg _))
  intro z hz out K big tiny band
  exact (model z hz (fun m => out (Or.inl m)) (good z hz (fun m => out (Or.inr m)))
    big tiny band).2

/-- With physical columns the phase slope is minus the signed field. -/
theorem signed_columns {α : ℝ} (pa : 0 < α) (sa : α ≤ 1 / 4) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
    ∀ {E e δ : ℝ}, P.waste ≤ E → 0 < e → e ≤ 1 → 1 ≤ E * e →
    e ≤ δ / 2 → δ ≤ slopeCutoffAngle →
    let tile := P.pinwheelCompletion
    let d := e ^ 2
    ∃ S : Set Point, MeasurableSet S ∧
      (∀ J : Set ℝ, MeasurableSet J →
        volume (S ∩ Prod.snd ⁻¹' J) ≤ ENNReal.ofReal (C * E / d ^ 2) +
          ENNReal.ofReal (C * E / e) * volume J) ∧
      ∀ z ∈ rect L L, z ∉ S → ∀ {K : ℝ}, (K + α) * d ≤ δ / 2 → (K + α) ^ 2 * d ≤ α →
        ‖capField tile δ z‖ ∈ Icc (3 * α * d) (K * d) →
        ∃ c : ℂ, ‖c‖ = 1 ∧
          d * (∫ y in rowSpan z.2 (1 / d),
            sectionError (fun t => horizontalCharacter tile (z.1, t))
              c (-signedField tile δ z) y) ≤ (1 + 12 * Real.pi) * α := by
  obtain ⟨C, pc, test⟩ := signed_lines pa sa
  refine ⟨C, pc, ?_⟩
  intro n L P hl E e δ he pe se large cut hs
  exact test P hl he pe se large cut hs .horizontal

end SquarePacking.Deficiency.LocalEstimates
