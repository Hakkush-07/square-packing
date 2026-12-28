module

public import SquarePacking.WastedSpace.SharpWaste.Gap.RunningBlocks
import Mathlib.Tactic.Linarith

/-! # Total cost of replacing the intervals by their running unions -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

namespace NodeChain

variable {n N : ℕ} {X : Finset ℕ} (C : NodeChain (stepNodes n N X))

def growth (J : Finset ℕ) := C.steps (stepStarts n N X) \ J.biUnion C.group

theorem growth_all {i j : ℕ} {J : Finset ℕ} (hi : i ∈ C.growth J) (hj : j ∈ C.group i) :
    j ∈ C.growth J := by
  have ai := Finset.mem_sdiff.mp hi
  refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hj).1,?_⟩
  intro h
  obtain ⟨k,hk,hj'⟩ := Finset.mem_biUnion.mp h
  exact ai.2 (Finset.mem_biUnion.mpr ⟨k,hk,by
    rw [← C.group_eq hj',C.group_eq hj]
    exact C.group_self ai.1⟩)

/-- Each withdrawal is used at most N times, including an observation
at a block boundary. -/
theorem growth_sum (pn : 0 < N) (J : Finset ℕ) (f : ℕ → ℝ≥0∞) :
    (∑ i ∈ C.growth J, ∑ j ∈ C.group i, f j) ≤ N * ∑ j ∈ C.growth J, f j := by
  let S := C.growth J
  have eq (i) (hi : i ∈ S) :
      C.group i = S.filter (fun j => C.node j / N = C.node i / N) := by
    ext j
    exact ⟨fun h => Finset.mem_filter.mpr ⟨C.growth_all hi h,(Finset.mem_filter.mp h).2⟩,
      fun h => Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1,
        (Finset.mem_filter.mp h).2⟩⟩
  apply le_trans (le_of_eq (Finset.sum_congr (s₂ := S) rfl (fun i hi => by
    rw [eq i hi,Finset.sum_filter])))
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  simp_rw [eq_comm (a := C.node j / N)]
  rw [← Finset.sum_filter,← eq j hj,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_left (Nat.cast_le.mpr (C.group_size pn j)) _

theorem union_integral {ι : Type*} (T : Finset ι) (U : ι → Set ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ l in ⋃ j ∈ T, U j, f l) ≤ ∑ j ∈ T, ∫⁻ l in U j, f l := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T out ih =>
    rw [Finset.sum_insert out,Finset.set_biUnion_insert]
    exact (lintegral_union_le ..).trans (add_le_add le_rfl ih)

theorem growth_excess (pn : 0 < N) (J : Finset ℕ) (U : ℕ → Set ℝ)
    (w : ℕ → ℝ → ℝ≥0∞) :
    (∑ i ∈ C.growth J, ∫⁻ l in C.running U i \ U i, w (C.origin i) l) ≤
      N * ∑ j ∈ C.growth J, ∫⁻ l in deletions U j, w (C.origin j) l := by
  apply le_trans _ (C.growth_sum pn J (fun j => ∫⁻ l in deletions U j, w (C.origin j) l))
  refine Finset.sum_le_sum fun i hi => ?_
  apply (lintegral_mono_set (C.running_loss U (Finset.mem_sdiff.mp hi).1)).trans
  apply (union_integral ..).trans_eq
  exact Finset.sum_congr rfl fun j hj => by rw [C.origin_eq hj]

end NodeChain

end SquarePacking.WastedSpace.SharpWaste.Gap
