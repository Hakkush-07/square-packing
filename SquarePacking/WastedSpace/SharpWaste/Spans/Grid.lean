module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Launch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A finite transverse grid for the whole board

Choose the same finite set of entering labels at every height.
Its closed cells cover the board and their open interiors are
disjoint.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

variable {v : Point → ℝ} {s W : ℝ}

def edge (W : ℝ) (i : ℤ) := i * W

theorem cell_width (W : ℝ) (i : ℤ) : edge W (i + 1) - edge W i = W := by
  simp [edge,add_mul]

theorem edge_order (pw : 0 < W) {i j : ℤ} (h : i < j) :
    edge W (i + 1) ≤ edge W j :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast Int.add_one_le_of_lt h) pw.le

theorem cell_cover (pw : 0 < W) (z : ℝ) :
    z ∈ Icc (edge W ⌊z / W⌋) (edge W (⌊z / W⌋ + 1)) := by
  unfold edge
  rw [Int.cast_add,Int.cast_one]
  exact ⟨(le_div_iff₀ pw).mp (Int.floor_le _), (div_le_iff₀ pw).mp (Int.lt_floor_add_one _).le⟩

theorem finite_grid (F : TransverseFlow v s) (cv : ContDiff ℝ 1 v)
    (pw : 0 < W) (L r : ℝ) :
    ∃ I : Finset ℤ, ∀ t ∈ Icc s r, ∀ z, F.position t z ∈ Icc 0 L →
      ∃ i ∈ I, z ∈ Icc (edge W i) (edge W (i + 1)) := by
  have c : Continuous F.label := continuous_iff_continuousAt.mpr fun p =>
    (F.hasFDerivAt_label cv p).continuousAt
  obtain ⟨C,hc⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc 0 L ×ˢ Icc s r) (f := fun p => F.label p / W) (c.div_const W).continuousOn
  obtain ⟨n,hn⟩ := exists_nat_gt (C+1)
  refine ⟨Finset.Icc (-(n : ℤ)) n,?_⟩
  intro t ht z hz
  have le := hc (F.position t z,t) ⟨hz,ht⟩
  rw [F.label_position, Real.norm_eq_abs,abs_le] at le
  refine ⟨⌊z / W⌋, Finset.mem_Icc.mpr ⟨?_,?_⟩,cell_cover pw z⟩
  · have k : -(n : ℝ) ≤ (⌊z / W⌋ : ℝ) := by linarith [Int.lt_floor_add_one (z / W)]
    exact_mod_cast k
  have k : (⌊z / W⌋ : ℝ) ≤ n := by linarith [Int.floor_le (z / W)]
  exact_mod_cast k

end SquarePacking.WastedSpace.SharpWaste.Spans
