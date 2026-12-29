module

public import SquarePacking.Deficiency.Sampling.Spatial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The energy of the joint sample

The measure ν can be counting measure on the selected strips times
length measure in rescaled height. The column labels are fixed in
spatial order. The profiles and the entries that vanish may vary with
the height.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace SquarePacking.Deficiency.Sampling

variable {X Z : Type*} [LinearOrder X] [MeasurableSpace Z]
  {ν : Measure Z} {u : Z → X → ℝ} {m : ℕ} {l r : ℕ → Option X} {A H : ℝ}

/-- Energy in the original tilt units. -/
def energy (ν : Measure Z) (u : Z → X → ℝ) (x : X) :=
  (∫ z, u z x ^ 2 ∂ν) / 2

private theorem value_integrable
    (iu : ∀ x ∈ columns m l, Integrable (fun z => u z x ^ 2) ν)
    (i : ℕ) (hi : i ∈ Finset.range m) :
    Integrable (fun z => value (u z) (l i) ^ 2) ν := by
  cases h : l i with
  | none => simp [value]
  | some x => exact iu x (mem_columns.mpr ⟨i, Finset.mem_range.mp hi, h⟩)

private theorem squares_integrable
    (iu : ∀ x ∈ columns m l, Integrable (fun z => u z x ^ 2) ν) :
    Integrable (fun z => squares m l (u z)) ν :=
  (integrable_finsetSum (Finset.range m) (value_integrable iu)).div_const _

theorem mean_energy (iu : ∀ x ∈ columns m l, Integrable (fun z => u z x ^ 2) ν) :
    mean m (fun i => value (energy ν u) (l i)) = (∫ z, squares m l (u z) ∂ν) / 2 := by
  have e (i : ℕ) :
      value (energy ν u) (l i) = (∫ z, value (u z) (l i) ^ 2 ∂ν) / 2 := by
    cases l i <;> simp [value, energy]
  unfold squares mean
  rw [integral_div, integral_finsetSum _ (value_integrable iu)]
  simp_rw [e]
  rw [← Finset.sum_div, div_right_comm]

/-- Integrate the pointwise two-list estimate with one jump budget.
Only the columns of this mesh need square-integrable profiles. -/
theorem energy_bound (ha : 0 < A)
    (iu : ∀ x ∈ columns m l ++ columns m r, Integrable (fun z => u z x ^ 2) ν)
    (caps : ∀ᵐ z ∂ν, Capped m A l (u z) ∧ Capped m A r (u z))
    (ij : Integrable (fun z => jumps m l r (u z)) ν)
    (jump : (∫ z, jumps m l r (u z) ∂ν) ≤ H / (4 * Real.sqrt 8)) :
    mean m (fun i => value (energy ν u) (l i)) + mean m (fun i => value (energy ν u) (r i)) ≤
      A * Real.sqrt A * OpenList.coefficient * H / (8 * Real.sqrt 8) := by
  have il : ∀ x ∈ columns m l, Integrable (fun z => u z x ^ 2) ν :=
    fun x hx => iu x (List.mem_append.mpr (Or.inl hx))
  have ir : ∀ x ∈ columns m r, Integrable (fun z => u z x ^ 2) ν :=
    fun x hx => iu x (List.mem_append.mpr (Or.inr hx))
  let c := A * Real.sqrt A * OpenList.coefficient
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg ha.le (Real.sqrt_nonneg _)) OpenList.coefficient_pos.le
  have point : (fun z => squares m l (u z) + squares m r (u z)) ≤ᵐ[ν]
      (fun z => c * jumps m l r (u z)) :=
    caps.mono fun _ h => spatial_bound ha h.1 h.2
  have b := integral_mono_ae ((squares_integrable il).add (squares_integrable ir))
    (ij.const_mul c) point
  simp only [Pi.add_apply] at b
  rw [integral_add (squares_integrable il) (squares_integrable ir), integral_const_mul] at b
  rw [mean_energy il, mean_energy ir, ← add_div]
  refine (div_le_div_of_nonneg_right
    (b.trans (mul_le_mul_of_nonneg_left jump hc)) zero_le_two).trans_eq ?_
  unfold c
  ring

end SquarePacking.Deficiency.Sampling
