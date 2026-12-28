module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Splitting total variation at a threshold

The two parts may be tested on different partitions. Take their
finite union before adding the two bounds. This also works for
infinite variation and arbitrary subsets of the real line.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

private theorem split_step (x y c : ℝ) :
    edist (min x c) (min y c) + edist (cut c x) (cut c y) = edist x y := by
  simp only [edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  congr 1
  have sum (a : ℝ) : min a c + cut c a = a := by
    unfold cut
    rcases le_total a c with h | h
    · rw [min_eq_left h, max_eq_right (by linarith), add_zero]
    rw [min_eq_right h, max_eq_left (by linarith)]
    ring
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (min_le_min h le_rfl)),
      abs_of_nonpos (sub_nonpos.mpr (cut_mono _ h)), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [sum x, sum y]
  rw [abs_of_nonneg (sub_nonneg.mpr (min_le_min h le_rfl)),
    abs_of_nonneg (sub_nonneg.mpr (cut_mono _ h)), abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [sum x, sum y]

private theorem split_finite (f : ℝ → ℝ) (c : ℝ) (s : Finset ℝ) :
    eVariationOn (fun t => min (f t) c) s + eVariationOn (fun t => cut c (f t)) s =
      eVariationOn f s := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | ne
    · simp
    have mx : IsGreatest (s : Set ℝ) (s.max' ne) :=
      ⟨Finset.max'_mem s ne, fun x hx => Finset.le_max' s x hx⟩
    have ls : IsLeast ({a} : Set ℝ) a := isLeast_singleton
    have le := (ha _ (Finset.max'_mem s ne)).le
    rw [Finset.coe_insert, show insert a (s : Set ℝ) = (s : Set ℝ) ∪ {a} by ext; simp]
    simp only [eVariationOn.union' _ mx ls le,
      eVariationOn.subsingleton _ (subsingleton_singleton), add_zero]
    rw [add_add_add_comm, ih, split_step]

private theorem variation_sup_finite (f : ℝ → ℝ) (S : Set ℝ) :
    eVariationOn f S = ⨆ s : {s : Finset ℝ // ↑s ⊆ S}, eVariationOn f (s.1 : Set ℝ) := by
  classical
  apply le_antisymm _ (iSup_le fun s => eVariationOn.mono f s.2)
  refine iSup_le ?_
  rintro ⟨n, u, hu, hm⟩
  let s := (Finset.range (n + 1)).image u
  have sub : (s : Set ℝ) ⊆ S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hm i
  apply le_iSup_of_le ⟨s, sub⟩
  exact eVariationOn.sum_le_of_monotoneOn_Iic (hu.monotoneOn _) (fun i hi =>
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩)

/-- The low and excess parts of a long window cost exactly its
original total variation. No monotonicity of the profile is needed. -/
theorem variation_split (f : ℝ → ℝ) (c : ℝ) (S : Set ℝ) :
    eVariationOn (fun t => min (f t) c) S + eVariationOn (fun t => cut c (f t)) S =
      eVariationOn f S := by
  classical
  let : Nonempty {s : Finset ℝ // ↑s ⊆ S} := ⟨∅, by simp⟩
  rw [variation_sup_finite _ S, variation_sup_finite (fun t => cut c (f t)) S]
  apply le_antisymm
  · rw [ENNReal.iSup_add]
    refine iSup_le fun s => ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun t => ?_
    have sub : (↑(s.val ∪ t.val) : Set ℝ) ⊆ S := by
      rw [Finset.coe_union]
      exact union_subset s.2 t.2
    apply le_trans _ (eVariationOn.mono f sub)
    rw [← split_finite f c]
    apply add_le_add <;> apply eVariationOn.mono <;> simp
  rw [variation_sup_finite f S]
  refine iSup_le fun s => ?_
  rw [← split_finite f c]
  exact add_le_add (le_iSup (fun s : {s : Finset ℝ // ↑s ⊆ S} =>
    eVariationOn (fun t => min (f t) c) (s.1 : Set ℝ)) s)
      (le_iSup (fun s : {s : Finset ℝ // ↑s ⊆ S} =>
        eVariationOn (fun t => cut c (f t)) (s.1 : Set ℝ)) s)

end SquarePacking.WastedSpace.SharpWaste.Charging
