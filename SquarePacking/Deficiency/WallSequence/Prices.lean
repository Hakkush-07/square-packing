module

public import SquarePacking.Deficiency.WallPrice.Physical
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One flatness scale for a finite family of wall tests -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WastedSpace.SharpWaste
open Filter Spans Charging PhysicalWindows
open WallEndpoints (left right)

/-- Index the cutoffs from three, so 3s ≤ 1 from the start. -/
def step (j : ℕ) : ℝ := 1 / ((j : ℝ) + 3)

theorem step_pos (j : ℕ) : 0 < step j := by unfold step; positivity

theorem step_small (j : ℕ) : 3 * step j ≤ 1 := by
  rw [step, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) j]

theorem decreasing : Antitone step := by
  intro i j ij
  exact one_div_le_one_div_of_le (by positivity) (add_le_add_left (by exact_mod_cast ij) 3)

theorem step_limit : Tendsto step atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop)

/-- Each fixed-stage constant can be absorbed by a small power of E.
The tolerance, inverse response slope and grid floor use the same scale.
The grid parameters do not depend on the test index. -/
def Prices (w : ℝ → ℝ) (γ α K D E : ℝ) (r : ℕ) :=
  ∀ j ≤ r, ∃ C B C₁ B₁ V : ℝ,
    0 < C ∧ 0 < B ∧ 0 < C₁ ∧ 0 < B₁ ∧ 0 < V ∧
    C + B + C₁ + B₁ + V ≤ E ^ (1 / 24 : ℝ) ∧
    WallPrice.Priced w γ (step j) (step r) α 10 (step r) K D C B C₁ B₁ V E

theorem prices {w : ℝ → ℝ} {γ : ℝ} (r : ℕ) (weight : Weight w γ (step r)) (K D : ℝ) :
    ∃ α > (0 : ℝ), ∀ᶠ E in atTop, Prices w γ α K D E r := by
  have tests : ∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ j ∈ Finset.range (r + 1),
      ∀ᶠ E : ℝ in atTop, ∃ C B C₁ B₁ V : ℝ,
        0 < C ∧ 0 < B ∧ 0 < C₁ ∧ 0 < B₁ ∧ 0 < V ∧
        C + B + C₁ + B₁ + V ≤ E ^ (1 / 24 : ℝ) ∧
        WallPrice.Priced w γ (step j) (step r) α 10 (step r) K D C B C₁ B₁ V E := by
    refine (eventually_all_finset _).mpr fun j _ => ?_
    obtain ⟨a, pa, ready⟩ := WallPrice.physical weight (step_pos j) (step_small j) (step_pos r)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds pa)]
      with α ha sa
    obtain ⟨C, B, C₁, B₁, V, pc, pb, pc₁, pb₁, pv, bound⟩ :=
      ready ha sa (le_refl 10) (step_pos r) K D
    filter_upwards [bound, (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 24)).eventually
      (eventually_ge_atTop (C + B + C₁ + B₁ + V))] with E price size
    exact ⟨C, B, C₁, B₁, V, pc, pb, pc₁, pb₁, pv, size, price⟩
  obtain ⟨α, ha, tests⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and tests).exists
  refine ⟨α, ha, ?_⟩
  filter_upwards [(eventually_all_finset _).mpr tests] with E h
  exact fun j hj => h j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

end SquarePacking.Deficiency.WallSequence
