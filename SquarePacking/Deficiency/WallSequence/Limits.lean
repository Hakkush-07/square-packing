module

public import SquarePacking.Deficiency.WallSequence.Choose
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

theorem board_limit (f : Limits p i l b h) : Tendsto (fun n => (p n).k) atTop atTop :=
  tendsto_atTop_mono (fun n => (p n).large) f.grows

theorem scale_limit (f : Limits p i l b h) (pc : 0 < c) :
    Tendsto (fun n => (p n).E) atTop atTop := by
  simpa only [Board.scale, Function.comp_def] using (growth pc).comp f.board_limit

theorem passages (f : Limits p i l b h) (pc : 0 < c) {ε τ : ℝ}
    (pe : 0 < ε) (pt : 0 < τ) (B K : ℝ) :
    ∀ᶠ n in atTop, ∀ dir, OrderedCover.Passages (testLine (p n).P dir) (p n).k (p n).E ε τ B K := by
  filter_upwards [f.board_limit.eventually (OrderedCover.typical_lines pc pe pt B K)] with n tests
  obtain ⟨a, pa, ak, inside⟩ := (p n).strict
  have pair := tests (p n).P pa ak inside ((p n).waste.trans_eq (p n).scale)
  rw [(p n).scale]
  intro dir
  cases dir
  · exact pair.2
  · exact pair.1

end Limits


end SquarePacking.Deficiency.WallSequence
