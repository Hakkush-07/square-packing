module

public import SquarePacking.Deficiency.WallSequence.Choose
public import SquarePacking.Deficiency.Rectangle.Passages
public import SquarePacking.Deficiency.WallPrice
public import SquarePacking.Deficiency.WallAllocation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Growth and ordered tests on a fixed wall -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open Filter WallAllocation Coefficients

/-- Ordered covering on just the physical lines parallel to a selected wall.
This is independent of convergence of the wall costs. -/
def HasPassages {c : ℝ} (p : ℕ → Board c) (dir : TransportDirection) : Prop :=
  ∀ {ε τ : ℝ}, 0 < ε → 0 < τ → ∀ B K : ℝ, ∀ᶠ n in atTop,
    OrderedCover.PassagesOn (testLine (p n).P dir) (p n).k (p n).height (p n).E ε τ B K

/-- Only the data at the wall witnessing a failed mesh inequality are
needed after the common subsequence has been chosen. -/
structure Limits {c : ℝ} (p : ℕ → Board c) (i : Fin 4) (l b : ℝ≥0∞) (h : ℕ → ℝ≥0∞) :
    Prop where
  grows : Tendsto (fun n => (p n).r) atTop atTop
  low : Tendsto (fun n => (p n).lowCost i) atTop (𝓝 l)
  mid : Tendsto (fun n => (p n).midCost i) atTop (𝓝 b)
  high : ∀ j, Tendsto (fun n => (p n).highCost j i) atTop (𝓝 (h j))
  bound : ∀ j, ∀ᶠ n in atTop, (p n).highCost j i ≤ 5
  finiteLow : l ≠ ∞
  finiteMid : b ≠ ∞
  finiteHigh : liminf h atTop ≠ ∞

namespace Limits

variable {c : ℝ} {p : ℕ → Board c} {i : Fin 4} {l b : ℝ≥0∞} {h : ℕ → ℝ≥0∞}

theorem board_limit (f : Limits p i l b h) : Tendsto (fun n => (p n).height) atTop atTop :=
  tendsto_atTop_mono (fun n => (p n).large) f.grows

theorem scale_limit (f : Limits p i l b h) (pc : 0 < c) :
    Tendsto (fun n => (p n).E) atTop atTop := by
  simpa only [Board.scale, Function.comp_def] using (growth pc).comp f.board_limit

/-- A square compression gives the requested tests for either choice of axis. -/
theorem passages (f : Limits p i l b h) (pc : 0 < c)
    (square : ∀ n, (p n).height = (p n).k ∧ SquareCompressed (p n).P) (dir : TransportDirection) :
    HasPassages p dir := by
  intro ε τ pe pt B K
  filter_upwards [f.board_limit.eventually (OrderedCover.typical_lines pc pe pt B K)] with n tests
  obtain ⟨same, a, pa, ak, inside⟩ := square n
  rw [same] at tests
  have pair := tests (p n).P pa ak inside ((p n).waste.trans_eq
    (by rw [(p n).scale, same]))
  rw [(p n).scale, same]
  cases dir
  · exact pair.2
  · exact pair.1

/-- Width compression alone supplies the rows used at both horizontal walls. -/
theorem horizontal_passages (f : Limits p i l b h) (pc : 0 < c)
    (width : ∀ n, (p n).original.StrictlyCompressed) : HasPassages p .horizontal := by
  intro ε τ pe pt B K
  filter_upwards [f.board_limit.eventually (Rectangle.horizontal_passages pc pe pt B K)]
    with n tests
  rw [(p n).scale]
  exact tests (p n).original (p n).P (p n).fits (p n).extension (width n)
    ((p n).extension.waste.symm.le.trans ((p n).waste.trans_eq (p n).scale))

end Limits

end SquarePacking.Deficiency.WallSequence
