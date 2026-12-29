module

public import SquarePacking.Deficiency.StripFlow.Sections
public import SquarePacking.Deficiency.StripFlow.Selection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The fixed-strip hypotheses outside one small set of heights

For any retained y take the working strip [y - 4H, y + 4H]. The
same exceptional set works for all row blocks meeting these heights. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripFlow

open WastedSpace.SharpWaste

open ColumnPitch StripCover

/-- All inputs from the geometry, before choosing any row labels. -/
structure Estimates {n k : ℕ} (P : Packing (Fin n) k k) (y H s e : ℝ) : Prop where
  bottom : 0 ≤ y - 4 * H
  top : y + 4 * H ≤ k
  sections : SectionBound P (y - 4 * H) (y + 4 * H) s
  density : ColumnPitch.density P (y - 4 * H) (y + 4 * H) ≤ s
  holes : holeArea P (Icc (y - 4 * H) (y + 4 * H)) ≤ s
  trace : ∃ path : ℝ → ℝ, Continuous path ∧
    (∀ x ∈ Icc (0 : ℝ) k, path x ∈ buffer (y - 4 * H) (y + 4 * H)) ∧
    (∫ x in Icc (0 : ℝ) k, traceEnergy P cap path x) ≤ 2 * e

/-- At cost e per label, the deleted length is at most 16H plus
a constant times waste/e. The energy bound has no factor of H. -/
theorem most_strips :
    ∃ C ≥ (1 : ℝ), ∀ {n k : ℕ} (P : Packing (Fin n) k k) {H e : ℝ},
      4 ≤ H → 0 < e → 48 * (C * (H * e)) ≤ 1 →
      16 * (k + 10 : ℝ) * e ^ 2 ≤ 1 → 128 * (k + 10 : ℝ) * e ≤ H ^ 2 →
      ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (16 * H + C * P.waste / e) ∧
        ∀ y ∈ Icc (0 : ℝ) k, y ∉ U → Estimates P y H (C * (H * e)) e := by
  obtain ⟨A, pa, select⟩ := selection
  obtain ⟨B, pb, sectionBound⟩ := Transport.sections
  obtain ⟨K, pk, speed⟩ := Transport.control
  let C := 1 + A + B + K
  have large : 1 ≤ C := by unfold C; linarith
  refine ⟨C, large, ?_⟩
  intro n k P H e h pe scale short small
  have ph : 0 < H := by linarith
  have bound := le_mul_of_one_le_left (mul_pos ph pe).le large
  have se : e ≤ 1 / 32 := by linarith [mul_le_mul_of_nonneg_right h pe.le]
  have reserve : 4 * K * e ≤ H := by
    have inc : K ≤ C := by unfold C; linarith
    have le := mul_le_mul_of_nonneg_right inc (mul_pos ph pe).le
    linarith only [h, scale, le, mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h pe.le) pk.le]
  obtain ⟨T, U, mu, size, ok⟩ := select P h pe se (by linarith)
  have nw := P.waste_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨U, mu, size.trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show A ≤ C by unfold C; linarith) nw) pe.le))), ?_⟩
  intro y hy out
  obtain ⟨g, den, holes⟩ := ok y hy out
  have move (t) (ht : t ∈ times k) := g.travel pk speed short small reserve ht
  have low := (g.inside (left_mem_Icc.mpr (by linarith))).1
  have high := (g.inside (right_mem_Icc.mpr (by linarith))).2
  refine ⟨by linarith, by linarith, ?_, den.trans bound, holes.trans bound,
    T.path y, T.F.continuous_trajectory y, ?_, g.trace short⟩
  · have cmp := mul_le_mul_of_nonneg_right (show B ≤ C by unfold C; linarith) (mul_pos ph pe).le
    exact (sectionBound T g pe short move).mono fun _ le => le.trans cmp
  intro t ht
  obtain ⟨l, u⟩ := abs_le.mp (move t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  exact ⟨by linarith, by linarith⟩

end SquarePacking.Deficiency.StripFlow
