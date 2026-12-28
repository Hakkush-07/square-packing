module

public import SquarePacking.WastedSpace.SharpWaste.Charging.WallChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Joining the smooth and interpolated intervals

A monotone primitive pays the smooth variation.  The primitive may
increase across a slab, but only the actual slab variation is needed there.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {f V : ℝ → ℝ} {l r M : ℝ}

def variation (M : ℝ) (f : ℝ → ℝ) (l r : ℝ) :=
  ENNReal.ofReal M * eVariationOn f (Icc l r)

theorem variation_le (nm : 0 ≤ M) (mono : Monotone V)
    (step : ∀ a ∈ Icc l r, ∀ b ∈ Icc l r, a ≤ b → M * |f b - f a| ≤ V b - V a) :
    variation M f l r ≤ ENNReal.ofReal (V r - V l) := by
  unfold variation eVariationOn
  rw [ENNReal.mul_iSup]
  apply iSup_le
  rintro ⟨n,u,hu,mem⟩
  change ENNReal.ofReal M * (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) ≤ _
  simp only [edist_dist,Real.dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _),← ENNReal.ofReal_mul nm,
    Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  apply (Finset.sum_le_sum (s := Finset.range n)
    (fun i _ => step _ (mem i) _ (mem (i + 1)) (hu (Nat.le_succ i)))).trans
  rw [Finset.sum_range_sub (fun i => V (u i))]
  exact sub_le_sub (mono (mem n).2) (mono (mem 0).1)

theorem variation_add (M : ℝ) (f : ℝ → ℝ) {x : ℝ} (lx : l ≤ x) (xr : x ≤ r) :
    variation M f l x + variation M f x r = variation M f l r := by
  unfold variation
  rw [← mul_add]
  congr 1
  simpa only [univ_inter] using eVariationOn.Icc_add_Icc f lx xr (mem_univ _)

theorem variation_join (S : Finset ℝ) (mono : Monotone V) (lr : l ≤ r)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x < y → x + 1 / 8 ≤ y - 1 / 8)
    (room : ∀ x ∈ S, slab x ⊆ Icc l r)
    (smooth : ∀ a b, l ≤ a → a ≤ b → b ≤ r → (∀ y ∈ Icc a b, outside S y) →
      variation M f a b ≤ ENNReal.ofReal (V b - V a)) :
    variation M f l r ≤ (∑ x ∈ S, variation M f (x - 1 / 8) (x + 1 / 8)) +
      ENNReal.ofReal (V r - V l) := by
  induction S using Finset.induction_on_max generalizing r with
  | empty => simpa using smooth l r le_rfl lr le_rfl (by simp [outside])
  | insert c U max ih =>
    have m := room c (Finset.mem_insert_self ..)
    have ab : c - 1 / 8 ≤ c + 1 / 8 := by linarith
    have la := (m (left_mem_Icc.mpr ab)).1
    have br := (m (right_mem_Icc.mpr ab)).2
    have sub := Finset.subset_insert c U
    have before (x) (hx : x ∈ U) := sep x (sub hx) c (Finset.mem_insert_self ..) (max x hx)
    have atStart (y) (hy : y ≤ c - 1 / 8) (o : outside U y) : outside (insert c U) y := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | u
      · exact le_abs.mpr (Or.inr (by linarith))
      exact o x u
    have left := ih la (fun x hx y hy => sep x (sub hx) y (sub hy))
      (fun x hx y hy => ⟨(room x (sub hx) hy).1, hy.2.trans (before _ hx)⟩)
      (fun a b u v w o => smooth a b u v (by linarith)
        (fun y hy => atStart y (hy.2.trans w) (o y hy)))
    have right := smooth _ _ (la.trans ab) br le_rfl (by
      intro y hy x hx
      apply le_abs.mpr
      left
      rcases Finset.mem_insert.mp hx with rfl | m
      · linarith [hy.1]
      linarith [hy.1,max x m])
    rw [← variation_add M f la (ab.trans br),← variation_add M f ab br,
      Finset.sum_insert (show c ∉ U from fun h => (max c h).false)]
    apply (add_le_add left (add_le_add le_rfl right)).trans
    rw [add_add_add_comm, add_comm (∑ x ∈ U, variation M f (x - 1 / 8) (x + 1 / 8)),
      ← ENNReal.ofReal_add (sub_nonneg.mpr (mono la)) (sub_nonneg.mpr (mono br))]
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith [mono ab]))

end SquarePacking.WastedSpace.SharpWaste.Charging
