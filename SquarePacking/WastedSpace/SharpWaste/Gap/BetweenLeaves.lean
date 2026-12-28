module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MissingStrips
import Mathlib.Tactic.Linarith

/-! # Every intervening point belongs to the strip spanned by the two observations -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans
open scoped Interval

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}

theorem strips_measurable {ι : Type} (I : Finset ι) (a b : ι → ℝ) (B : ℝ) :
    MeasurableSet (strips G I a b B) := by
  have eq : strips G I a b B = ⋃ i ∈ I, {z : Point |
      G.position z.2 (a i) - B ≤ z.1 ∧ z.1 ≤ G.position z.2 (b i) + B} := by
    ext z
    simp only [strips,mem_ofPred_eq,mem_iUnion,exists_prop]
  rw [eq]
  apply MeasurableSet.biUnion I.countable_toSet
  intro i _
  exact (measurableSet_le
    (((G.continuous_trajectory (a i)).comp continuous_snd).measurable.sub_const B)
    measurable_fst).inter (measurableSet_le measurable_fst
      (((G.continuous_trajectory (b i)).comp continuous_snd).measurable.add_const B))

theorem TransversePair.in_strip (h : TransversePair F G)
    {I : Finset ℕ} {i : ℕ} (hi : i ∈ I) (a b : ℕ → ℝ) {B : ℝ} (nb : 0 ≤ B)
    (z t : ℝ) (ht : t ∈ uIoc (leafTime F G (a i) z) (leafTime F G (b i) z)) :
    (F.sectionPath z t).swap ∈
      strips G I (fun j => min (a j) (b j)) (fun j => max (a j) (b j)) B := by
  have m := (crossing_increasing F G h.other h.symm.normal z).monotone
  have lo := m ht.1.le
  have up := m ht.2
  rw [m.map_min,h.across_label,h.across_label] at lo
  rw [m.map_max,h.across_label,h.across_label] at up
  have p := (G.strictMono_position (F.position t z)).monotone
  have eq : G.position (F.position t z) (crossingLabel F G z t) = t :=
    G.position_label (t,F.position t z)
  refine ⟨i,hi,?_,?_⟩
  · exact (sub_le_self _ nb).trans ((p lo).trans_eq eq)
  exact eq.symm.trans_le ((p up).trans (le_add_of_nonneg_right nb))

end SquarePacking.WastedSpace.SharpWaste.Gap
