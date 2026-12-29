module

public import SquarePacking.Deficiency.WallPrice.Fatou
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # Fixed wall budgets across changing samples

Take a common limit of the full costs for each fixed cutoff
before choosing a sample and its packing subsequence. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPrice

open WastedSpace.SharpWaste

open Filter
open scoped Topology

/-- Finite Fatou for the four high and transverse costs. The low and
middle parts have the same limit for every triple. -/
theorem four_walls (base : Fin 4 → ℝ≥0∞) (cost : ℕ → Fin 4 → ℝ≥0∞)
    (bound : ∀ j, ∑ s, (base s + cost j s) ≤ 4) :
    ∑ s, (base s + liminf (fun j => cost j s) atTop) ≤ 4 := by
  have step := lintegral_liminf_le (μ := Measure.count) (u := atTop)
    (f := fun j s => base s + cost j s) (fun _ => measurable_of_countable _)
  simp only [lintegral_count, tsum_fintype] at step
  have move (s) : liminf (fun j => base s + cost j s) atTop =
      base s + liminf (fun j => cost j s) atTop :=
    liminf_const_add atTop (fun j => cost j s) (base s)
      (by isBoundedDefault) (by isBoundedDefault)
  simp_rw [move] at step
  exact step.trans ((liminf_le_liminf (Eventually.of_forall bound)).trans_eq (liminf_const _))

/-- A sample can require its own packing subsequence. The total masses
must converge along n for each fixed j before that subsequence is chosen.
A uniform error for a fixed j may vanish only as j grows. -/
theorem sample_budget (total : ℕ → ℕ → ℝ≥0∞) (H err : ℕ → ℝ≥0∞)
    (fixed : ∀ j, Tendsto (total j) atTop (𝓝 (H j)))
    (small : Tendsto err atTop (𝓝 0))
    (pick : ℕ → ℕ) (later : Tendsto pick atTop atTop)
    (charge : ℕ → ℕ → ℝ≥0∞)
    (bound : ∀ j, ∀ᶠ n in atTop, charge j n ≤ total j (pick n) + err j) :
    liminf (fun j => liminf (charge j) atTop) atTop ≤ liminf H atTop := by
  have per (j) : liminf (charge j) atTop ≤ H j + err j :=
    (liminf_le_liminf (bound j)).trans_eq
      (((fixed j).comp later).add (tendsto_const_nhds (x := err j))).liminf_eq
  exact (liminf_le_liminf (Eventually.of_forall per)).trans_eq
    (ENNReal.liminf_add_of_right_tendsto_zero small H)

end SquarePacking.Deficiency.WallPrice
