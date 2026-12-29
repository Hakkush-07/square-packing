module

public import SquarePacking.Deficiency.ColumnPitch.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From horizontal phase control to a physical array for ordered covering

For a fixed strip the inputs are the integrated horizontal phase and
tilt defects on sections, the local waste, and one comparison path.
The array, signed slope representatives, row phases, pitch estimates,
and translated row selections are all conclusions.

The separate flow argument must supply these estimates on most strips. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.ColumnPitch

open StripCover

/-- The finite construction in (O9)–(O13). The bounds on T and W
allow both ends of the window to move. No lower bound on a shortening
is needed, and the construction itself does not use strict compression.

Here s bounds three local costs. A bounds the signed field energy along one path.
The chosen array and the two error functions work simultaneously for
every subsequent weight and test. -/
theorem from_sections :
    ∃ C > (0 : ℝ), ∀ {n k : ℕ} (P : Packing (Fin n) k k)
      {l u s A δ : ℝ} {path : ℝ → ℝ},
      0 ≤ l → u ≤ k → 0 ≤ s → 3 * s ≤ 1 / 16 → 0 < δ → δ ≤ Real.pi / 8 → 3 * s ≤ δ / 2 →
      SectionBound P l u s → density P l u ≤ s → holeArea P (Icc l u) ≤ s →
      Continuous path → (∀ x ∈ Icc (0 : ℝ) k, path x ∈ buffer l u) →
      (∫ x in Icc (0 : ℝ) k, traceEnergy P δ path x) ≤ A →
      ∀ {a h N : ℕ} {Y ζ : ℝ},
      let Q := 2 * A + 12 * C * s ^ 2
      let T := Real.sqrt (k * Q)
      let V := 4 * C * s + Q
      let J := 2 * s + 33 * s * T + 2 * V + Q
      let W := (k + 1 : ℝ) * ζ + 2 * J
      l + 2 ≤ a → (a : ℝ) + h + 1 ≤ u → 0 < ζ → 42 * W ≤ 1 →
      l + 3 + (2 * T + 6 * W) ≤ Y → Y + (2 * T + 6 * W) + N + 3 ≤ u →
      ∃ (L : StripCover.Layout k N) (τ r : ℕ → ℝ),
        L.Matches P a h (index P) τ r ∧ L.m = 12 * s ∧ L.B = 9 * s ∧
        Bounds L τ r Q T V J W := by
  obtain ⟨C, pc, vertical⟩ := vertical_comparison
  refine ⟨C, pc, ?_⟩
  intro n k P l u s A δ path bot top ns tiny pd sd low sections den holes cy py cost
    a h N Y ζ Q T V J W lower upper pz sw lowerY upperY
  have al := sections.aligned bot top ns tiny
  have lines := vertical P pd sd l u
  obtain ⟨b, peak⟩ := peaks P l u (index P)
  let D := al.band lines low peak pc
  have energy : D.energy ≤ Q := by
    apply (al.energy lines low peak pc py (trace_integrable P pd cy)).trans
    unfold Q
    linarith only [cost, mul_le_mul_of_nonneg_left den (show 0 ≤ s * C by positivity)]
  have total : D.total ≤ T := Band.total_bound energy
  have osc : D.variation ≤ V := by
    apply (al.variation_bound lines low peak pc).trans
    exact add_le_add (mul_le_mul_of_nonneg_left den (by positivity)) energy
  have fee : D.costBound ≤ J := by
    change 2 * holeArea P (Icc l u) + (3 * s + 10 * (3 * s)) * D.total +
      2 * D.variation + D.energy ≤ J
    unfold J
    linarith only [holes, mul_le_mul_of_nonneg_left total ns, osc, energy]
  have spare : D.reserve ζ ≤ W := add_le_add le_rfl (mul_le_mul_of_nonneg_left fee zero_le_two)
  obtain ⟨L, m, margin, columns, bnd⟩ := D.construct (fun _ _ => rfl) energy total osc
    fee spare lower upper pz sw lowerY upperY
  refine ⟨L, D.τ, D.phaseError, m, margin.trans ?_, columns.trans ?_, bnd⟩
  · change 4 * (3 * s) = _
    ring
  change 3 * (3 * s) = _
  ring

end SquarePacking.Deficiency.ColumnPitch
