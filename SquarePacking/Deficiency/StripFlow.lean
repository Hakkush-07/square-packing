module

public import SquarePacking.Deficiency.StripFlow.Strips
public import SquarePacking.Deficiency.ColumnPitch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Aligned arrays on most blocks of the integer board

Use the same exceptional heights for every placement of a block of
h rows. A single retained height in the block supplies the auxiliary
strip for all its rows, with 2h intervals for the triangular weights.
All remaining hypotheses are numerical. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripFlow

open WastedSpace.SharpWaste

open ColumnPitch StripCover

/-- From an actual packing to the arrays for the ordered covering.
Here C controls the transport costs and A is the absolute constant in
the comparison of column angles. The estimates themselves do not
require strict compression. -/
theorem most_blocks :
    ∃ C A : ℝ, 1 ≤ C ∧ 0 < A ∧
    ∀ {n k h : ℕ} (P : Packing (Fin n) k k) {e ζ : ℝ},
      let s := C * (h * e)
      let Q := 4 * e + 12 * A * s ^ 2
      let T := Real.sqrt (k * Q)
      let V := 4 * A * s + Q
      let J := 2 * s + 33 * s * T + 2 * V + Q
      let W := (k + 1 : ℝ) * ζ + 2 * J
      4 ≤ h → 0 < e → 48 * s ≤ 1 →
      16 * (k + 10 : ℝ) * e ^ 2 ≤ 1 → 128 * (k + 10 : ℝ) * e ≤ (h : ℝ) ^ 2 →
      0 < ζ → 42 * W ≤ 1 → 3 + 2 * T + 6 * W ≤ 3 * h →
      ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (16 * h + C * P.waste / e) ∧
        ∀ a : ℕ, (∃ y ∈ rows a h, y ∈ Icc (0 : ℝ) k ∧ y ∉ U) →
          a + h ≤ k ∧ holeArea P (rows a h) ≤ s ∧
          ∃ (L : Layout k (h + h)) (τ r : ℕ → ℝ),
            L.Matches P a h (index P) τ r ∧ L.m = 12 * s ∧ L.B = 9 * s ∧
            Bounds L τ r Q T V J W := by
  obtain ⟨C, lc, strips⟩ := most_strips
  obtain ⟨A, pa, make⟩ := from_sections
  refine ⟨C, A, lc, pa, ?_⟩
  intro n k h P e ζ s Q T V J W height pe scale short small pz sw room
  have h4 : 4 ≤ (h : ℝ) := by exact_mod_cast height
  have ns : 0 ≤ s := mul_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) pe.le)
  obtain ⟨U, mu, size, ok⟩ := strips P h4 pe scale short small
  refine ⟨U, mu, size, ?_⟩
  rintro a ⟨y, ⟨l, u⟩, hy, out⟩
  have est := ok y hy out
  have left : y - 4 * h + 2 ≤ a := by linarith
  have right : (a : ℝ) + h + 1 ≤ y + 4 * h := by linarith
  have inside : (a : ℝ) + h ≤ k := by linarith [est.top]
  have piece : rows a h ⊆ Icc (y - 4 * h) (y + 4 * h) :=
    Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨by exact_mod_cast inside, (holeArea_mono P piece).trans est.holes, ?_⟩
  obtain ⟨path, cont, fit, energy⟩ := est.trace
  have data := make P est.bottom est.top ns (by linarith) cap_pos cap_range
    (by unfold cap; linarith) est.sections est.density est.holes cont fit energy
    (N := h + h) (Y := y - h) left right pz
  rw [show 2 * (2 * e) = 4 * e by ring] at data
  have lower : y - 4 * h + 3 + (2 * T + 6 * W) ≤ y - h := by linarith only [room]
  have upper : y - h + (2 * T + 6 * W) + ((h + h : ℕ) : ℝ) + 3 ≤ y + 4 * h := by
    rw [Nat.cast_add]
    linarith only [room]
  exact data sw lower upper

end SquarePacking.Deficiency.StripFlow
