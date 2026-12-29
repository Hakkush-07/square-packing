module

public import SquarePacking.WastedSpace.SharpWaste.Spans.DirectionRows
public import SquarePacking.WastedSpace.SharpWaste.Spans.PathFlat
import Mathlib.Tactic.Linarith

/-! # Signed fits on physical columns

A single exceptional set for strip concentration and sampling a column.
Use the full trace on the symmetric interval of radius 1/d. The turn
takes an increasing height to an increasing row coordinate and conjugates
the character, so the slope on the original column has a minus sign.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.LocalEstimates

open SquarePacking.WastedSpace.SharpWaste
open SquarePacking.WastedSpace.SharpWaste.Spans

private theorem column_fit {n : ℕ} {L δ r α d : ℝ} {P : Packing (Fin n) L L}
    {z : Point} (hl : 0 ≤ L) (fit : TraceFit P .horizontal δ r α d z.swap) :
    let tile := P.pinwheelCompletion
    ∃ c : ℂ, ‖c‖ = 1 ∧
      (∫ y in rowSpan z.2 r, sectionError (fun t => horizontalCharacter tile (z.1, t))
        c (-signedField tile δ z) y) ≤ (1 + 12 * Real.pi) * α * d * r ^ 2 := by
  change ShortFit (Quarter.packing P).pinwheelCompletion δ r α d (boardTurn L z) at fit
  obtain ⟨c, hc, err⟩ := fit.2.2
  rw [Quarter.signed] at err
  refine ⟨Quarter.reversePhase L c, ?_, ?_⟩
  · simp only [Quarter.reversePhase, norm_mul, norm_gridPhase, RCLike.norm_conj, hc, one_mul]
  apply le_trans _ err
  apply le_of_eq
  apply setIntegral_congr_fun measurableSet_Icc
  intro y _
  have eq : horizontalCharacter P.pinwheelCompletion (z.1, y) =
      Quarter.reversePhase L (rowCharacter (Quarter.packing P).pinwheelCompletion
        (boardTurn L z).2 y) := by
    change _ = Quarter.reversePhase L (verticalCharacter _ (boardTurn L (z.1, y)))
    rw [Quarter.turned_phase P hl, Quarter.reverse_twice]
  dsimp only [sectionError]
  rw [eq, Quarter.reverse_error]

private theorem trace_fit {n : ℕ} {L δ r α d : ℝ} {P : Packing (Fin n) L L}
    {z : Point} (hl : 0 ≤ L) (dir : TransportDirection)
    (fit : TraceFit P dir δ r α d z.swap) :
    let tile := P.pinwheelCompletion
    ∃ c : ℂ, ‖c‖ = 1 ∧
      (∫ y in rowSpan z.2 r, sectionError (phaseSection tile dir z.1)
        c (reading tile δ dir z.swap) y) ≤ (1 + 12 * Real.pi) * α * d * r ^ 2 := by
  cases dir with
  | horizontal => exact column_fit hl fit
  | vertical =>
    change ShortFit P.pinwheelCompletion δ r α d z.swap at fit
    exact fit.2.2

/-- In coordinates (section, height), flatness across the span yields
a signed phase model along the height coordinate, on either axis. -/
theorem axis_traces {M α : ℝ} (hm : 10 ≤ M) (ha : 0 < α) (sa : α ≤ 1 / 4) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {d δ : ℝ}, 0 < d → d ≤ 1 → 0 < δ → δ ≤ Real.pi / 8 →
      ∀ dir : TransportDirection, let tile := P.pinwheelCompletion
      ∃ S : Set Point, MeasurableSet S ∧ volume S ≤ ENNReal.ofReal (C * P.waste / d ^ 2) ∧
        ∀ z ∈ rect L L, z ∉ S →
          phaseFlat tile (across dir) M d α ((across dir).physical z) →
        ∀ {K : ℝ}, (K + α) * d ≤ δ / 2 → (K + α) ^ 2 * d ≤ α →
          ‖capField tile δ (dir.physical z.swap)‖ ∈ Icc (3 * α * d) (K * d) →
          ¬phaseFlat tile dir M d α (dir.physical z.swap) ∧
          ∃ c : ℂ, ‖c‖ = 1 ∧
            d * (∫ y in rowSpan z.2 (1 / d),
              sectionError (phaseSection tile dir z.1) c
                (reading tile δ dir z.swap) y) ≤ (1 + 12 * Real.pi) * α := by
  obtain ⟨C, pc, rows⟩ := direction_rows hm ha sa
  refine ⟨C, pc, ?_⟩
  intro n L P hl d δ pd sd pδ sδ dir tile
  obtain ⟨S, ms, size, good⟩ := rows P hl pd sd pδ sδ
    (show 0 < 1 / d by positivity) le_rfl dir
  have flip : MeasurePreserving Prod.swap (volume : Measure Point) volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  refine ⟨Prod.swap ⁻¹' S, flip.measurable ms, ?_, ?_⟩
  · rw [flip.measure_preimage ms.nullMeasurableSet]
    apply size.trans_eq
    rw [show 1 / d * d ^ 3 = d ^ 2 by field_simp]
  intro z hz out flat K cut small band
  have board : z.swap ∈ rect L L := ⟨hz.2, hz.1⟩
  have h := cross_flat (P := P) (d := across dir) (z := z) hl flat
  rw [across_twice] at h
  obtain ⟨fit, away⟩ := good z.swap board out h (T := K) cut small band
  have rad : 0 ≤ M / d := div_nonneg (by linarith) pd.le
  have center : z.swap ∈ box z.swap (M / d) := by
    rw [mem_box_iff, sub_self, sub_self, abs_zero]
    exact ⟨rad, rad⟩
  obtain ⟨c, unit, model⟩ := trace_fit (z := z) hl dir fit
  refine ⟨?_, c, unit, ?_⟩
  · exact away z.swap center
  apply (mul_le_mul_of_nonneg_left model pd.le).trans_eq
  field_simp

/-- Physical columns, with the minus sign on the horizontal phase. -/
theorem column_traces {M α : ℝ} (hm : 10 ≤ M) (ha : 0 < α) (sa : α ≤ 1 / 4) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {d δ : ℝ}, 0 < d → d ≤ 1 → 0 < δ → δ ≤ Real.pi / 8 →
      let tile := P.pinwheelCompletion
      ∃ S : Set Point, MeasurableSet S ∧ volume S ≤ ENNReal.ofReal (C * P.waste / d ^ 2) ∧
        ∀ z ∈ rect L L, z ∉ S → phaseFlat tile .vertical M d α z →
        ∀ {K : ℝ}, (K + α) * d ≤ δ / 2 → (K + α) ^ 2 * d ≤ α →
          ‖capField tile δ z‖ ∈ Icc (3 * α * d) (K * d) →
          ¬phaseFlat tile .horizontal M d α z ∧
          ∃ c : ℂ, ‖c‖ = 1 ∧
            d * (∫ y in rowSpan z.2 (1 / d),
              sectionError (fun t => horizontalCharacter tile (z.1, t))
                c (-signedField tile δ z) y) ≤ (1 + 12 * Real.pi) * α := by
  obtain ⟨C, pc, test⟩ := axis_traces hm ha sa
  refine ⟨C, pc, ?_⟩
  intro n L P hl d δ pd sd hp hs
  exact test P hl pd sd hp hs .horizontal

end SquarePacking.Deficiency.LocalEstimates
