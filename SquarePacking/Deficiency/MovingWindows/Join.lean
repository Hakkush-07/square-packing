module

public import SquarePacking.WastedSpace.SharpWaste.Charging.IntervalCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Adding a reference variation across disjoint slabs

Use an additive interval bound on the smooth pieces and on the slabs.
The additional cost of each complete slab is allowed to vary. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.MovingWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {l r M : ℝ} {f g s : ℝ → ℝ}

/-- A comparison on increments needs no bounded variation hypothesis. -/
theorem two_variations (M : ℝ) (step : ∀ x ∈ Icc l r, ∀ y ∈ Icc l r,
    |f x - f y| ≤ |g x - g y| + |s x - s y|) :
    variation M f l r ≤ variation M g l r + variation M s l r := by
  unfold variation
  rw [← mul_add]
  apply mul_le_mul_right
  refine iSup_le ?_
  rintro ⟨n, u, hu, hm⟩
  refine le_trans ?_ (add_le_add (eVariationOn.sum_le (f := g) (n := n) hu hm)
    (eVariationOn.sum_le (f := s) (n := n) hu hm))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (step _ (hm _) _ (hm _))

/-- Charge each slope increment on its own interval. In particular the
cost on a slab can be positive even if the frozen discrepancy is zero. -/
theorem join (S : Finset ℝ) (cost : ℝ → ℝ≥0∞) (base : ℝ → ℝ → ℝ≥0∞)
    (add : ∀ {a b c}, a ≤ b → b ≤ c → base a b + base b c = base a c)
    (lr : l ≤ r)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x < y → x + 1 / 8 ≤ y - 1 / 8)
    (room : ∀ x ∈ S, slab x ⊆ Icc l r)
    (smooth : ∀ a b, l ≤ a → a ≤ b → b ≤ r → (∀ y ∈ Icc a b, outside S y) →
      variation M f a b ≤ base a b)
    (piece : ∀ x ∈ S, variation M f (x - 1 / 8) (x + 1 / 8) ≤
      cost x + base (x - 1 / 8) (x + 1 / 8)) :
    variation M f l r ≤ (∑ x ∈ S, cost x) + base l r := by
  induction S using Finset.induction_on_max generalizing r with
  | empty => simpa using smooth l r le_rfl lr le_rfl (by simp [outside])
  | insert c T mx ih =>
    have m := room c (Finset.mem_insert_self ..)
    have ab : c - 1 / 8 ≤ c + 1 / 8 := by linarith
    have la := (m (left_mem_Icc.mpr ab)).1
    have br := (m (right_mem_Icc.mpr ab)).2
    have sub := Finset.subset_insert c T
    have before (x) (hx : x ∈ T) := sep x (sub hx) c (Finset.mem_insert_self ..) (mx x hx)
    have left := ih la (fun x hx y hy => sep x (sub hx) y (sub hy))
      (fun x hx y hy => ⟨(room x (sub hx) hy).1, hy.2.trans (before x hx)⟩)
      (fun a b u v w o => smooth a b u v (w.trans (ab.trans br)) (by
        intro y hy x hx
        rcases Finset.mem_insert.mp hx with rfl | ht
        · exact le_abs.mpr (Or.inr (by linarith [hy.2]))
        exact o y hy x ht)) (fun x hx => piece x (sub hx))
    have right := smooth _ _ (la.trans ab) br le_rfl (by
      intro y hy x hx
      apply le_abs.mpr
      left
      rcases Finset.mem_insert.mp hx with rfl | ht
      · linarith [hy.1]
      linarith [hy.1, mx x ht])
    rw [← variation_add M f la (ab.trans br), ← variation_add M f ab br,
      Finset.sum_insert (show c ∉ T from fun h => (mx c h).false)]
    apply (add_le_add left (add_le_add (piece c (Finset.mem_insert_self ..)) right)).trans_eq
    rw [add_assoc (cost c) _ _, add ab br, add_add_add_comm,
      add la (ab.trans br), add_comm _ (cost c)]

end SquarePacking.Deficiency.MovingWindows
