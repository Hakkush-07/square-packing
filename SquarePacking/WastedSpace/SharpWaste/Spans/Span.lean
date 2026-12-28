module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Masks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cutoffs at the two ends of a span

Subtract two increasing ramps. Their total variation on disjoint
sections is at most two, independently of the transition width.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

structure Gate (χ : ℝ → ℝ) : Prop extends Cut χ where
  split : ∃ f g : ℝ → ℝ, Monotone f ∧ Monotone g ∧
    (∀ x, f x ∈ Icc 0 1) ∧ (∀ x, g x ∈ Icc 0 1) ∧ χ = f - g

theorem span_gate {a b w : ℝ} (pw : 0 < w) (room : 2 * w ≤ b - a) :
    ∃ χ, Gate χ ∧ (∀ x ∉ Ioo a b, χ x = 0) ∧ ∀ x ∈ Icc (a + w) (b - w), χ x = 1 := by
  let f (a x : ℝ) := ramp ((x - a) / w)
  have mono (a) : Monotone (f a) := fun _ _ xy =>
    ramp_mono (div_le_div_of_nonneg_right (sub_le_sub_right xy a) pw.le)
  have range (a x) : f a x ∈ Icc 0 1 := ramp_range _
  have zero (a x) (h : x ≤ a) : f a x = 0 := by
    unfold f ramp
    rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) pw.le),
      min_eq_right zero_le_one]
  have one (a x) (h : a + w ≤ x) : f a x = 1 :=
    min_eq_left ((show 1 ≤ (x - a) / w from (le_div_iff₀ pw).mpr (by linarith)).trans
      (le_max_left ..))
  refine ⟨f a - f (b - w),⟨⟨by unfold f ramp; fun_prop,?_⟩,
    f a,f (b - w),mono _,mono _,range _,range _,rfl⟩,?_,?_⟩
  · intro x
    rw [Pi.sub_apply]
    exact ⟨sub_nonneg.mpr (ramp_mono (div_le_div_of_nonneg_right (by linarith) pw.le)),
      (sub_le_self _ (range _ _).1).trans (range _ _).2⟩
  · intro x hx
    rw [Pi.sub_apply]
    by_cases h : x ≤ a
    · rw [zero _ _ h,zero (b - w) x (by linarith),sub_self]
    have l : b ≤ x := le_of_not_gt fun k => hx ⟨lt_of_not_ge h,k⟩
    rw [one _ _ (by linarith),one _ _ (by linarith),sub_self]
  intro x hx
  rw [Pi.sub_apply,one _ _ hx.1,zero _ _ hx.2,sub_zero]

variable {α : Type*} {S : Finset α} {a b : α → ℝ}

def OrderedStrips (S : Finset α) (a b : α → ℝ) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → b i ≤ a j ∨ b j ≤ a i

theorem OrderedStrips.disjoint (sep : OrderedStrips S a b) :
    (S : Set α).PairwiseDisjoint (fun i => Ioo (a i) (b i)) := by
  intro i hi j hj ne
  apply Set.disjoint_left.mpr
  intro x hx hy
  change x ∈ Ioo (a i) (b i) at hx
  change x ∈ Ioo (a j) (b j) at hy
  rcases sep i hi j hj ne with h | h <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem OrderedStrips.range (sep : OrderedStrips S a b) {f : ℝ → ℝ} (mf : Monotone f)
    (bound : ∀ x, f x ∈ Icc 0 1) :
    ∑ i ∈ S, (f (b i) - f (a i)) ≤ 1 := by
  let U (i : α) := Ioo (f (a i)) (f (b i))
  have sub : ⋃ i ∈ S, U i ⊆ Ioo 0 1 :=
    iUnion₂_subset fun i _ => Ioo_subset_Ioo (bound _).1 (bound _).2
  have sep' : OrderedStrips S (f ∘ a) (f ∘ b) := fun i hi j hj ne =>
    (sep i hi j hj ne).imp (@mf _ _) (@mf _ _)
  have up := measure_mono (μ := volume) sub
  rw [measure_biUnion_finset (f := U) sep'.disjoint (fun _ _ => measurableSet_Ioo),
    Real.volume_Ioo,sub_zero] at up
  apply le_trans _ (ENNReal.toReal_mono ENNReal.ofReal_ne_top up |>.trans_eq
    (ENNReal.toReal_ofReal zero_le_one))
  rw [ENNReal.toReal_sum (fun i _ => by
    unfold U
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top)]
  apply Finset.sum_le_sum
  intro i _
  unfold U; rw [Real.volume_Ioo]
  rw [ENNReal.toReal_ofReal']
  exact le_sup_left

theorem Gate.variation {χ : ℝ → ℝ} (c : Gate χ) (ab : ∀ i ∈ S, a i ≤ b i)
    (sep : OrderedStrips S a b) :
    (∑ i ∈ S, |χ (b i) - χ (a i)|) ≤ 2 := by
  obtain ⟨f,g,m,n,p,q,rfl⟩ := c.split
  have step (i) (hi : i ∈ S) :
      |(f - g) (b i) - (f - g) (a i)| ≤ (f (b i) - f (a i)) + (g (b i) - g (a i)) := by
    simp only [Pi.sub_apply]
    exact abs_le.mpr (by constructor <;> linarith [m (ab i hi),n (ab i hi)])
  apply (Finset.sum_le_sum step).trans
  rw [Finset.sum_add_distrib]
  linarith [sep.range m p,sep.range n q]

end SquarePacking.WastedSpace.SharpWaste.Spans
