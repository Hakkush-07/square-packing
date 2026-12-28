module

public import SquarePacking.WastedSpace.SharpWaste.Charging.VariationJoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The actual interpolated and clipped profile

First interpolate the absolute discrepancy on complete slabs.
Only then take the positive part and the comparison transform.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {S : Finset ℝ} {P φ : ℝ → ℝ} {M c l r : ℝ}

open Classical in
def patched (S : Finset ℝ) (P : ℝ → ℝ) (t : ℝ) :=
  if h : ∃ x ∈ S, t ∈ slab x then
    interpolate P (h.choose - 1 / 8) (h.choose + 1 / 8) t else P t

def profile (S : Finset ℝ) (P φ : ℝ → ℝ) (M c : ℝ) (t : ℝ) :=
  φ (cut (c / M) (patched S P t))

theorem patched_outside {t : ℝ} (h : outside S t) (P : ℝ → ℝ) : patched S P t = P t := by
  unfold patched
  split
  case isFalse => rfl
  case isTrue e =>
    have m := e.choose_spec
    have a := m.2.1
    have b := m.2.2
    rcases le_abs.mp (h _ m.1) with u | u
    · have t1 : t = e.choose + 1 / 8 := by linarith
      have ne : e.choose + 1 / 8 - (e.choose - 1 / 8) ≠ 0 := by linarith
      rw [show interpolate P _ _ t = _ from congrArg
        (interpolate P (e.choose - 1 / 8) (e.choose + 1 / 8)) t1,interpolate,div_self ne]
      simp only [sub_self,zero_mul,one_mul,zero_add]
      exact congrArg P t1.symm
    have t1 : t = e.choose - 1 / 8 := by linarith
    rw [show interpolate P _ _ t = _ from congrArg
      (interpolate P (e.choose - 1 / 8) (e.choose + 1 / 8)) t1,interpolate,sub_self]
    simp only [zero_div,sub_zero,one_mul,zero_mul,add_zero]
    exact congrArg P t1.symm

def Spaced (S : Finset ℝ) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 / 3 ≤ |x - y|

theorem patched_on (sep : Spaced S) (P : ℝ → ℝ) {x : ℝ} (hx : x ∈ S) :
    EqOn (patched S P) (interpolate P (x - 1 / 8) (x + 1 / 8)) (slab x) := by
  intro t ht
  have h : ∃ u ∈ S, t ∈ slab u := ⟨x,hx,ht⟩
  have u := h.choose_spec
  have eq : h.choose = x := by
    by_contra ne
    exact (sep _ u.1 x hx ne).not_gt (abs_lt.mpr (by
      constructor <;> linarith [u.2.1,u.2.2,ht.1,ht.2]))
  rw [patched,dite_eq_left h,eq]

theorem patched_cost (sep : Spaced S) (P φ : ℝ → ℝ) (M c : ℝ) {x : ℝ} (hx : x ∈ S) :
    variation M (profile S P φ M c) (x - 1 / 8) (x + 1 / 8) = slabCost P φ M c x := by
  unfold variation slabCost
  congr 1
  exact eVariationOn.congr fun t ht => by rw [profile,patched_on sep P hx ht]

def included (S : Finset ℝ) (l r : ℝ) :=
  S.filter fun x => l ≤ x - 1 / 8 ∧ x + 1 / 8 ≤ r

theorem included_mem {x} (m : x ∈ included S l r) : x ∈ S ∧ slab x ⊆ Icc l r := by
  obtain ⟨u,a,b⟩ := Finset.mem_filter.mp m
  exact ⟨u,Icc_subset_Icc a b⟩

theorem outside_included (left : outside S l) (right : outside S r)
    {t : ℝ} (ht : t ∈ Icc l r) (o : outside (included S l r) t) : outside S t := by
  intro x hx
  by_contra! h
  have m : x ∈ included S l r := by
    refine Finset.mem_filter.mpr ⟨hx,?_,?_⟩
    · rcases le_abs.mp (left _ hx) with u | u <;> linarith [ht.1,abs_lt.mp h]
    rcases le_abs.mp (right _ hx) with u | u <;> linarith [ht.2,abs_lt.mp h]
  exact h.not_ge (o x m)

end SquarePacking.WastedSpace.SharpWaste.Charging
