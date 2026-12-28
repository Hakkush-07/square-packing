module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ReverseClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both clocks and interval tests survive compression of the gaps -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

namespace NodeChain

variable {n N k m : ℕ} {X Y : Finset ℕ}
    {l u v ε t z : ℝ} {D : ℝ → Bool → ℝ} {ok : ℝ → Prop}
    {side : Bool} (C : NodeChain (stepNodes n N X))

def heights (z d : ℝ) (i : ℕ) := z + C.node i * d

theorem ordered (z d : ℝ) : Monotone (C.heights z d) ∨ Antitone (C.heights z d) := by
  rcases le_total 0 d with h|h
  · exact .inl fun _ _ e => add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (C.mono e)) h)
  exact .inr fun _ _ e => add_le_add le_rfl
    (mul_le_mul_of_nonpos_right (Nat.cast_le.mpr (C.mono e)) h)

theorem from_block {i b j : ℕ} (e : b * N + j = C.node i) (d z : ℝ) :
    C.heights z d i = z + b * (N * d) + j * d := by
  rw [heights,← e,Nat.cast_add,Nat.cast_mul]
  ring

theorem timed {i : ℕ} (hi : i ∈ C.steps (stepStarts n N X)) (d z : ℝ) :
    C.heights z d (i + 1) = C.heights z d i + d := by
  obtain ⟨ix,hit⟩ := Finset.mem_filter.mp hi
  have eq := (C.next (Finset.mem_range.mp ix).le (start_nodes _ hit).2).2
  rw [heights,heights,eq,Nat.cast_succ]
  ring

theorem sample (test : BlockSample (Finset.range n) N k m l u v ε t
    (fun z => D z side) (fun z => ok z ∧ BackwardTest l u v ε k m (fun x => D x (!side)) z)
    z X Y) :
    let h := C.heights z (k * v)
    (∀ i, h i ∈ Icc l u ∧ ok (h i)) ∧
    PairedTicks (C.steps (stepStarts n N X)) (fun i => D (h i)) side (k / (m : ℝ)) (k * ε) := by
  intro h
  have data (i) : h i ∈ Icc l u ∧ ok (h i) ∧
      BackwardTest l u v ε k m (fun x => D x (!side)) (h i) := by
    have use {b j : ℕ} (hb : b < n) (off : b ∉ X) (hj : j ≤ N) (eq : b * N + j = C.node i) :
        h i ∈ Icc l u ∧ ok (h i) ∧
          BackwardTest l u v ε k m (fun x => D x (!side)) (h i) := by
      unfold h
      rw [C.from_block eq]
      exact ((test b (Finset.mem_range.mpr hb)).1 off).1 j hj
    rcases Finset.mem_union.mp (C.mem i) with hit|hit
    · obtain ⟨b,hb,off,j,hj,e⟩ := mem_starts.mp hit
      exact use hb off hj.le e
    obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp hit
    obtain ⟨b,hb,off,j,hj,rfl⟩ := mem_starts.mp hx
    exact use hb off (show j + 1 ≤ N from hj) (by omega)
  refine ⟨fun i => ⟨(data i).1,(data i).2.1⟩,?_,?_⟩
  · intro i hi
    obtain ⟨b,hb,off,j,hj,e⟩ := mem_starts.mp (Finset.mem_filter.mp hi).2
    dsimp only [h]
    rw [C.timed hi,C.from_block e,show z + b * (N * (k * v)) + j * (k * v) + k * v =
      z + b * (N * (k * v)) + (j + 1 : ℝ) * (k * v) by ring]
    exact ((test b (Finset.mem_range.mpr hb)).1 off).2 j hj
  intro i hi
  have eq : h (i + 1) - k * v = h i := by
    unfold h
    rw [C.timed hi,add_sub_cancel_right]
  have rev := (data (i + 1)).2.2 (data (i + 1)).1 (eq.symm ▸ (data i).1)
  rwa [eq] at rev

end NodeChain

end SquarePacking.WastedSpace.SharpWaste.Gap
