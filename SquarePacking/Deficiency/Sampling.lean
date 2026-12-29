module

public import SquarePacking.Deficiency.Sampling.Ordered
public import SquarePacking.Deficiency.Sampling.Labels
public import SquarePacking.Deficiency.Sampling.Energy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From the ordered covering to a wall inequality

* `ordered_mesh` selects both sides using one cap integral in physical units.
* `stable_labels` fixes a common order for the distinct selected columns.
* `mesh_limit` uses convergence on just this sample and one integrated jump bound.
* `wall_inequality` refines the mesh before removing the tolerance.

The physical transfers, primitive estimate and limiting profile data
are explicit hypotheses. This does not construct them from a packing.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Topology

namespace SquarePacking.Deficiency.Sampling

variable {A Y L B H ξ : ℝ} {m : ℕ}

private theorem mean_limit {v : ℕ → ℕ → ℝ} {q : ℕ → ℝ}
    (h : ∀ i < m, Tendsto (fun k => v k i) atTop (𝓝 (q i))) :
    Tendsto (fun k => mean m (v k)) atTop (𝓝 (mean m q)) :=
  (tendsto_finsetSum (f := fun i k => v k i) (a := q) (Finset.range m)
    fun i hi => h i (Finset.mem_range.mp hi)).div_const _

/-- Pass to the packing limit for one mesh. The arrays v and w read the
selected energies in cap order on a common subsequence. T is the right
side of `ordered_mesh` before rescaling by Y. Its upper estimate only
has to hold in the limit, with a tolerance ξ independent of the mesh. -/
theorem mesh_limit {X Z : Type*} [LinearOrder X] [MeasurableSpace Z]
    {ν : Measure Z} {u : Z → X → ℝ} {l r : ℕ → Option X}
    {v w : ℕ → ℕ → ℝ} {T : ℕ → ℝ} (ha : 0 < A) (hy : 0 < Y)
    (paid : ∀ᶠ k in atTop, A * (2 * (m / (m + 1 : ℝ)) - mean m (v k) - mean m (w k)) ≤ T k)
    (total : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, Y * T k ≤ L * B / 2 + ξ + δ)
    (left : ∀ i < m, Tendsto (fun k => v k i) atTop (𝓝 (value (energy ν u) (l i))))
    (right : ∀ i < m, Tendsto (fun k => w k i) atTop (𝓝 (value (energy ν u) (r i))))
    (iu : ∀ x ∈ columns m l ++ columns m r, Integrable (fun z => u z x ^ 2) ν)
    (caps : ∀ᵐ z ∂ν, Capped m A l (u z) ∧ Capped m A r (u z))
    (ij : Integrable (fun z => jumps m l r (u z)) ν)
    (jump : (∫ z, jumps m l r (u z) ∂ν) ≤ H / (4 * Real.sqrt 8)) :
    Y * A * (2 * (m / (m + 1 : ℝ)) -
      A * Real.sqrt A * OpenList.coefficient * H / (8 * Real.sqrt 8)) ≤ L * B / 2 + ξ := by
  have e := energy_bound ha iu caps ij jump
  have lim := ((((mean_limit left).const_sub (2 * (m / (m + 1 : ℝ)))).sub
    (mean_limit right)).const_mul A).const_mul Y
  apply le_of_forall_pos_le_add
  intro δ hd
  have cost := le_of_tendsto lim (b := L * B / 2 + ξ + δ) (by
    filter_upwards [paid, total δ hd] with k hk bound
    exact (mul_le_mul_of_nonneg_left hk hy.le).trans bound)
  linarith only [cost, mul_le_mul_of_nonneg_left e (mul_pos hy ha).le]

private theorem mesh_ratio :
    Tendsto (fun m : ℕ => (m : ℝ) / (m + 1 : ℝ)) atTop (𝓝 1) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  change 1 - 1 / ((m : ℝ) + 1) = _
  field_simp
  ring

/-- Refine the mesh first. Different meshes can use different witnesses,
profiles and subsequences, with the same three wall budgets. -/
theorem wall_inequality
    (mesh : ∀ ξ : ℝ, 0 < ξ → ∀ᶠ m : ℕ in atTop,
      Y * A * (2 * (m / (m + 1 : ℝ)) -
        A * Real.sqrt A * OpenList.coefficient * H / (8 * Real.sqrt 8)) ≤ L * B / 2 + ξ) :
    4 * Y * A * (1 - A * Real.sqrt A * OpenList.coefficient * H / (16 * Real.sqrt 8)) ≤
      L * B := by
  have lim := ((mesh_ratio.const_mul 2).sub_const
    (A * Real.sqrt A * OpenList.coefficient * H / (8 * Real.sqrt 8))).const_mul (Y * A)
  have h := le_of_forall_pos_le_add (fun ξ hξ => le_of_tendsto lim (mesh ξ hξ))
  rw [show (16 : ℝ) * Real.sqrt 8 = 8 * Real.sqrt 8 * 2 by ring, ← div_div]
  linarith only [h]

end SquarePacking.Deficiency.Sampling
