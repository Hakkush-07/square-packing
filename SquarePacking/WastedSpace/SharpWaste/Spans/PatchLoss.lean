module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Guaranteed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing interpolation errors inside one tube

Each patch costs at most the time integral of a nonnegative majorant
over its own slab. No factor counting the slabs is needed.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

theorem patch_loss {T : Set ℝ} {S : Finset ℝ} {B l r M : ℝ} {P g : ℝ → ℝ}
    (data : Slabs T B S) (left : outside S l) (right : outside S r)
    (cp : Continuous P) (pm : 0 < M) (cg : Continuous g) (nn : ∀ t, 0 ≤ g t)
    (move : ∀ c ∈ included S l r, ∀ x ∈ slab c, ∀ y ∈ slab c,
      |P x - P y| ≤ (∫ t in slab c, g t) / M) :
    (∫ t in Icc l r, M * |patched S P t - P t|) ≤ ∫ t in Icc l r, g t := by
  let J := included S l r
  let U := ⋃ c ∈ J, slab c
  let L := fun t => M * |patched S P t - P t|
  have cl : Continuous L :=
    continuous_const.mul (((continuous_patched data.separated cp).sub cp).abs)
  have apart : (J : Set ℝ).PairwiseDisjoint slab :=
    fun _ hi _ hj ne => data.disjoint (included_mem hi).1 (included_mem hj).1 ne
  have sub : U ⊆ Icc l r := iUnion₂_subset fun _ h => (included_mem h).2
  have mu : MeasurableSet U := MeasurableSet.biUnion J.countable_toSet
    (fun _ _ => measurableSet_Icc)
  have eq : (∫ t in Icc l r, L t) = ∫ t in U, L t := by
    rw [← integral_indicator mu, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ U
    · rw [indicator_of_mem ht, indicator_of_mem (sub ht)]
    rw [indicator_of_notMem ht]
    by_cases time : t ∈ Icc l r
    · have out : outside J t := by
        intro c hc
        by_contra! h
        exact ht (mem_iUnion₂.mpr ⟨c,hc,by
          unfold slab; constructor <;> linarith [abs_lt.mp h]⟩)
      rw [indicator_of_mem time]
      simp [L,patched_outside (outside_included left right time out)]
    exact indicator_of_notMem time _
  change (∫ t in Icc l r, L t) ≤ _
  rw [eq]
  refine le_trans ?_ (setIntegral_mono_set cg.integrableOn_Icc
    (ae_of_all _ nn) (Filter.Eventually.of_forall sub))
  rw [show U = ⋃ c ∈ J, slab c from rfl,
    integral_biUnion_finset J (s := slab) (fun _ _ => measurableSet_Icc) apart
      (fun _ _ => cl.integrableOn_Icc),
    integral_biUnion_finset J (s := slab) (fun _ _ => measurableSet_Icc) apart
      (fun _ _ => cg.integrableOn_Icc)]
  refine Finset.sum_le_sum fun c hc => ?_
  let A := ∫ t in slab c, g t
  have na : 0 ≤ A := integral_nonneg nn
  refine (setIntegral_mono_on (cl.integrableOn_Icc)
    (integrableOn_const (C := A) measure_Icc_lt_top.ne) measurableSet_Icc ?_).trans ?_
  · intro t ht
    change M * |patched S P t - P t| ≤ A
    rw [patched_on data.separated P (included_mem hc).1 ht]
    have pos : c - 1 / 8 < c + 1 / 8 := by linarith
    exact (le_div_iff₀' pm).mp (interpolate_error pos ht
      (move c hc _ ⟨le_rfl,pos.le⟩ t ht) (move c hc _ ⟨pos.le,le_rfl⟩ t ht))
  rw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul]
  exact mul_le_of_le_one_left na (max_le (by linarith) (by norm_num))

end SquarePacking.WastedSpace.SharpWaste.Spans
