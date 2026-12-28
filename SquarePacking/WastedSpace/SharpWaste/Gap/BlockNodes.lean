module

public import SquarePacking.WastedSpace.SharpWaste.Gap.CommonShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Separate the width step from the observation step -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

private def forbidden (U : Set ℝ) (n : ℕ) (h : ℝ) :=
  ⋃ j ∈ Finset.range n, (fun x : ℝ => x + j * h) ⁻¹' U

private theorem forbidden_size {U : Set ℝ} (mu : MeasurableSet U) {A : ℝ}
    (bound : volume U ≤ ENNReal.ofReal A) (n : ℕ) (h : ℝ) :
    MeasurableSet (forbidden U n h) ∧ volume (forbidden U n h) ≤ ENNReal.ofReal (n * A) := by
  refine ⟨(Finset.range n).measurableSet_biUnion fun j _ => (measurable_id'.add_const _) mu,?_⟩
  unfold forbidden
  apply (measure_biUnion_finset_le ..).trans
  simp only [measure_preimage_add_right,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  exact mul_le_mul_right bound _

/-- Check V at the n+1 observations and U at the k clock steps per
transition. Test W just at the start of the block. Consecutive blocks
share a displacement and their common endpoint is tested from both. -/
theorem block_nodes (I : Finset ℕ) (a : ℝ) {n k : ℕ} {h A B C : ℝ}
    (pn : 0 < n) (pk : 0 < k) (nh : h ≠ 0)
    {U V W : Set ℝ} (mu : MeasurableSet U) (mv : MeasurableSet V) (mw : MeasurableSet W)
    (na : 0 ≤ A) (pb : 0 < B) (pc : 0 < C) (cu : volume U ≤ ENNReal.ofReal A)
    (cv : volume V ≤ ENNReal.ofReal B) (cw : volume W ≤ ENNReal.ofReal C) :
    let d := k * h
    let q := n * d
    ∃ z ∈ Ioc a (a + |q|), ∃ X Y : Finset ℕ, X ⊆ I ∧ Y ⊆ I ∧
      |q| * X.card ≤ 2 * (n * (k : ℝ) * A + (n + 1 : ℝ) * B) ∧ |q| * Y.card ≤ 2 * C ∧
      ∀ i ∈ I, let x := z + i * q
        (i ∉ X → (∀ j : ℕ, j ≤ n → x + j * d ∉ V) ∧
          ∀ j : ℕ, j < n → ∀ t : ℕ, t < k → x + j * d + t * h ∉ U) ∧ (i ∉ Y → x ∉ W) := by
  intro d q
  have nq : q ≠ 0 := by
    unfold q d
    exact mul_ne_zero (by positivity) (mul_ne_zero (by positivity) nh)
  obtain ⟨mx,cx⟩ := forbidden_size mu cu (n * k) h
  obtain ⟨my,cy⟩ := forbidden_size mv cv (n + 1) d
  let Z := forbidden U (n * k) h ∪ forbidden V (n + 1) d
  have cost : volume Z ≤ ENNReal.ofReal (n * (k : ℝ) * A + (n + 1 : ℝ) * B) := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      ENNReal.ofReal_add (show 0 ≤ n * (k : ℝ) * A by positivity)
        (show 0 ≤ (n + 1 : ℝ) * B by positivity)] using
      (measure_union_le ..).trans (add_le_add cx cy)
  obtain ⟨z,hz,cz,cs⟩ := common_shift I a nq (mx.union my) mw (by positivity) pc cost cw
  refine ⟨z,hz,markedBlocks I q Z z,markedBlocks I q W z,fun _ hi => (mem_markedBlocks.mp hi).1,
    fun _ hi => (mem_markedBlocks.mp hi).1,cz,cs,?_⟩
  intro i hi x
  refine ⟨?_,fun out hx => out (mem_markedBlocks.mpr ⟨hi,hx⟩)⟩
  intro out
  have ok : x ∉ Z := fun hx => out (mem_markedBlocks.mpr ⟨hi,hx⟩)
  refine ⟨fun j hj bad => ok (.inr (mem_iUnion₂.mpr
    ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),bad⟩)),?_⟩
  intro j hj t ht bad
  have step : j * k + t < n * k := (Nat.add_lt_add_left ht (j * k)).trans_le
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hj)
  apply ok
  left
  refine mem_iUnion₂.mpr ⟨j * k + t,Finset.mem_range.mpr step,?_⟩
  change x + ↑(j * k + t) * h ∈ U
  rw [Nat.cast_add,Nat.cast_mul,add_mul,← add_assoc,mul_assoc]
  exact bad

end SquarePacking.WastedSpace.SharpWaste.Gap
