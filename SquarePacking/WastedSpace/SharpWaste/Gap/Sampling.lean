module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Delay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Costs on the mesh at a fixed block size
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

/-- All lengths are divided by the high return length w. The reference
time T is S/w. A gap consumes one transition, with no ordinary clock time.
The error allowance b³T can be imposed after fixing the block time b.
An ordinary observation has duration ε. -/
structure Mesh (b T ε : ℝ) where
  indices : Finset ℕ
  step : ℕ → Step ε
  jumps : Finset ℕ
  resetBlocks : Finset ℕ
  jump_indices : jumps ⊆ indices
  jumps_nonzero : ∀ i ∈ jumps, (step i).reset
  reset_indices : resetBlocks ⊆ indices
  reset_time : ∑ i ∈ resetBlocks, (step i).duration ≤ b * jumps.card
  gains : ∑ i ∈ indices, (step i).gain ≤ T + b ^ 3 * T
  drops : ∑ i ∈ indices, (step i).drop ≤ T + b ^ 3 * T
  clock : T - b ^ 3 * T ≤ ∑ i ∈ indices, (step i).duration
  noise : ∑ i ∈ indices, (step i).error ≤ b ^ 3 * T

namespace Mesh

variable {b T ε : ℝ} (m : Mesh b T ε)

def exceptional := ∑ i ∈ m.indices, (m.step i).cost
def resetGain := ∑ i ∈ m.resetBlocks, (m.step i).gain

/-- The gain allowance on resets involves their duration and the bad
step charges. No term proportional to the number of observations occurs. -/
theorem reset_gain (he : 0 ≤ ε) :
    m.resetGain ≤ b * m.jumps.card + m.exceptional + b ^ 3 * T := by
  have h := Finset.sum_le_sum (s := m.resetBlocks) fun i _ => (m.step i).gain_le he
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at h
  exact h.trans (add_le_add (add_le_add m.reset_time
    (Finset.sum_le_sum_of_subset_of_nonneg m.reset_indices (fun i _ _ => (m.step i).nonneg)))
    ((Finset.sum_le_sum_of_subset_of_nonneg m.reset_indices
      (fun i _ _ => (m.step i).tolerance)).trans m.noise))

theorem estimates (pb : 0 < b) (sb : b ≤ 1) (pt : 0 < T)
    (pe : 0 ≤ ε) (se : ε ≤ 1 / 2) (fine : ε ≤ b ^ 3) :
    m.exceptional ≤ 8 * b ^ 3 * T ∧ (m.jumps.card : ℝ) ≤ 10 * T ∧
    m.resetGain ≤ 19 * b * T := by
  have sub : b ^ 3 ≤ b := pow_le_of_le_one pb.le sb (by decide)
  have slack := mul_le_mul_of_nonneg_right (sub.trans sb) pt.le
  have h := sampled_budget m.indices m.step pe se m.gains m.drops m.clock m.noise
  have cost : m.exceptional ≤ 8 * b ^ 3 * T := by
    unfold exceptional
    linarith only [h,mul_le_mul_of_nonneg_left slack pe,mul_le_mul_of_nonneg_right fine pt.le]
  have jumps : (m.jumps.card : ℝ) ≤ 10 * T := by
    have count := count_resets m.indices m.step pe se m.jumps m.jump_indices m.jumps_nonzero
    linarith only [count,m.gains,m.drops,m.noise,slack]
  exact ⟨cost,jumps,by
    linarith only [m.reset_gain pe,cost,mul_le_mul_of_nonneg_left jumps pb.le,
      mul_le_mul_of_nonneg_right sub pt.le]⟩

end Mesh

end SquarePacking.WastedSpace.SharpWaste.Gap
