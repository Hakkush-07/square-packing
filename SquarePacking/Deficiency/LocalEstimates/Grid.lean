module

public import SquarePacking.Deficiency.LocalEstimates.Sections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Marking strips by the mass of exceptional labels

Use half-open cells so the three translates of a finite family can each
be summed without overlaps. Only the triple enlargement is used to mark
a cell. The chosen strips themselves remain disjoint.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.LocalEstimates

open SquarePacking.WastedSpace.SharpWaste
open SquarePacking.WastedSpace.SharpWaste.Spans

variable {R L D H : ℝ} {U : Set ℝ} {S : Set Point}

/-- Transverse coordinates of the strip of index i. -/
def cell (R : ℝ) (i : ℤ) := Ico (i * R) ((i + 1 : ℝ) * R)

def cells (R : ℝ) (F : Finset ℤ) := ⋃ i ∈ F, cell R i

theorem cells_measurable (R : ℝ) (F : Finset ℤ) : MeasurableSet (cells R F) :=
  F.finite_toSet.measurableSet_biUnion (fun _ _ => measurableSet_Ico)

theorem cell_index (pr : 0 < R) {x : ℝ} {i : ℤ} : x ∈ cell R i ↔ ⌊x / R⌋ = i := by
  rw [Int.floor_eq_iff, le_div_iff₀ pr, div_lt_iff₀ pr]
  rfl

theorem cells_apart (pr : 0 < R) (F : Finset ℤ) :
    (F : Set ℤ).PairwiseDisjoint (cell R) := by
  rw [pairwiseDisjoint_iff]
  rintro i _ j _ ⟨x, a, b⟩
  exact ((cell_index pr).mp a).symm.trans ((cell_index pr).mp b)

theorem cells_volume (pr : 0 < R) (F : Finset ℤ) :
    volume (cells R F) = ENNReal.ofReal (F.card * R) := by
  rw [cells, measure_biUnion_finset (cells_apart pr F) (fun _ _ => measurableSet_Ico)]
  have len (i : ℤ) : volume (cell R i) = ENNReal.ofReal R := by
    rw [cell, Real.volume_Ico, show (i + 1 : ℝ) * R - i * R = R by ring]
  simp only [len, Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

private def triple (R : ℝ) (i : ℤ) :=
  cell R (i + -1) ∪ cell R (i + 0) ∪ cell R (i + 1)

private theorem triple_mem (small : D ≤ R) {i : ℤ} {x y : ℝ}
    (hx : x ∈ cell R i) (near : |x - y| ≤ D) : y ∈ triple R i := by
  obtain ⟨l, r⟩ := abs_le.mp near
  obtain ⟨a, b⟩ := hx
  unfold triple cell
  push_cast
  by_cases lo : y < i * R
  · exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
  by_cases hi : y < (i + 1 : ℝ) * R
  · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
  exact Or.inr ⟨by linarith, by linarith⟩

private theorem triple_mass (pr : 0 < R) (mu : MeasurableSet U) (F : Finset ℤ) :
    ∑ i ∈ F, volume (U ∩ triple R i) ≤ 3 * volume U := by
  let m := fun (j i : ℤ) => volume (U ∩ cell R (i + j))
  have bound (j : ℤ) : ∑ i ∈ F, m j i ≤ volume U := by
    have sep : (F : Set ℤ).PairwiseDisjoint (fun i => U ∩ cell R (i + j)) := by
      rw [pairwiseDisjoint_iff]
      rintro i _ k _ ⟨x, a, b⟩
      exact add_right_cancel (((cell_index pr).mp a.2).symm.trans ((cell_index pr).mp b.2))
    unfold m
    rw [← measure_biUnion_finset sep (fun _ _ => mu.inter measurableSet_Ico)]
    exact measure_mono (iUnion₂_subset fun _ _ => inter_subset_left)
  calc
    _ ≤ ∑ i ∈ F, (m (-1) i + m 0 i + m 1 i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [triple, inter_union_distrib_left, inter_union_distrib_left]
      exact (measure_union_le ..).trans (add_le_add (measure_union_le ..) le_rfl)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      exact (add_le_add (add_le_add (bound (-1)) (bound 0)) (bound 1)).trans_eq (by ring)

/-- Every section of every unmarked cell loses at most H + D. -/
theorem mark_strips (h : SectionBound L D U S) (mu : MeasurableSet U)
    (pr : 0 < R) (small : D ≤ R) (H : ℝ) :
    ∃ F : Finset ℤ, (F.card : ℝ≥0∞) * ENNReal.ofReal H ≤ 3 * volume U ∧
      ∀ i ∉ F, ∀ t : ℝ,
        volume {x ∈ cell R i | (x, t) ∈ S} ≤ ENNReal.ofReal H + ENNReal.ofReal D := by
  classical
  let grid : Finset ℤ := Finset.Icc 0 ⌊L / R⌋
  let F := grid.filter fun i => ENNReal.ofReal H < volume (U ∩ triple R i)
  refine ⟨F, ?_, ?_⟩
  · rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le).trans
      (triple_mass pr mu F)
  intro i hi t
  by_cases mem : i ∈ grid
  · have mass : volume (U ∩ triple R i) ≤ ENNReal.ofReal H :=
      le_of_not_gt fun bad => hi (Finset.mem_filter.mpr ⟨mem, bad⟩)
    exact (h.local_width t _ (triple R i)
      ((measurableSet_Ico.union measurableSet_Ico).union measurableSet_Ico)
      (fun _ hx _ near => triple_mem small hx near)).trans (add_le_add mass le_rfl)
  have empty : {x ∈ cell R i | (x, t) ∈ S} = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro x ⟨hx, hs⟩
    have board : x ∈ Icc 0 L := (h.board hs).1
    apply mem
    rw [← (cell_index pr).mp hx]
    exact Finset.mem_Icc.mpr ⟨Int.floor_nonneg.mpr (div_nonneg board.1 pr.le),
      Int.floor_mono (div_le_div_of_nonneg_right board.2 pr.le)⟩
  rw [empty, measure_empty]
  exact bot_le

end SquarePacking.Deficiency.LocalEstimates
