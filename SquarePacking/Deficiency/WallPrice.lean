module

public import SquarePacking.Deficiency.WallPrice.Mesh
public import SquarePacking.Deficiency.WallPrice.Physical
public import SquarePacking.Deficiency.Wall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Prices and limits for the four walls

The local statement physical prices a jump at finite scale. Use
sum_strips, residual_limit and sample_mesh on each sample, after
fixing the common costs. The mesh hypothesis below still requires
geometric selection and convergence on the packing sequence. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPrice

open WastedSpace.SharpWaste

open Filter
open scoped Topology

/-- Choose the common packing subsequence before requesting mesh
inequalities. The low and middle limits do not depend on j, while
the high budget uses the lower limit over the cutoff sequence. -/
theorem coefficient {C : ℝ} (pc : 0 < C)
    (L B : ℕ → Fin 4 → ℝ≥0∞) (H : ℕ → ℕ → Fin 4 → ℝ≥0∞)
    (area : ∀ j, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∑ s, (2 * L n s + 2 * B n s + H j n s) ≤ ENNReal.ofReal (4 + ε))
    (mesh : ∀ (pick : ℕ → ℕ) (l b : Fin 4 → ℝ≥0∞) (h : ℕ → Fin 4 → ℝ≥0∞),
      StrictMono pick →
      (∀ s, Tendsto (fun n => L (pick n) s) atTop (𝓝 (l s))) →
      (∀ s, Tendsto (fun n => B (pick n) s) atTop (𝓝 (b s))) →
      (∀ j s, Tendsto (fun n => H j (pick n) s) atTop (𝓝 (h j s))) →
      (∀ j s, ∀ᶠ n in atTop, H j (pick n) s ≤ 5) →
      ∀ s, l s ≠ ∞ → b s ≠ ∞ → liminf (fun j => h j s) atTop ≠ ∞ →
      ∀ A : ℝ, 0 < A → ∀ ξ : ℝ, 0 < ξ → ∀ᶠ m : ℕ in atTop,
        C ^ (-(8 / 3 : ℝ)) * A * (2 * (m / (m + 1 : ℝ)) -
          A * Real.sqrt A * OpenList.coefficient * (liminf (fun j => h j s) atTop).toReal /
            (8 * Real.sqrt 8)) ≤ (l s).toReal * (b s).toReal / 2 + ξ) :
    Wall.critical ≤ C := by
  obtain ⟨pick, l, b, h, mono, low, mid, high, costs, total⟩ := common_limits L B H area
  have later (j s) : ∀ᶠ n in atTop, H j (pick n) s ≤ 5 := by
    have step : 2 * l s + 2 * b s + h j s ≤ 4 :=
      (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ s)).trans (costs j)
    have bound : h j s < 5 := (le_add_self.trans step).trans_lt (by norm_num)
    exact (high j s).eventually (ge_mem_nhds bound)
  obtain ⟨finite, real⟩ := real_budget (h := fun s => liminf (fun j => h j s) atTop) total
  apply Wall.coefficient_of_mesh (l := fun s => (l s).toReal)
    (b := fun s => (b s).toReal) (h := fun s => (liminf (fun j => h j s) atTop).toReal)
    pc (fun _ => ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩) real
  exact fun s => mesh pick l b h mono low mid high later s
    (finite s).1 (finite s).2.1 (finite s).2.2

end SquarePacking.Deficiency.WallPrice
