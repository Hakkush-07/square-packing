module

public import SquarePacking.Finite.Goebel.StackRounding
import Mathlib.Tactic.Linarith

/-! # Moving a finite family of parallel stacks onto one lattice

The intervals of allowed starts at all stack heights have the same centre.
Shrinking the gaps to unit spacing never requires a stack to move farther
from this centre. Both endpoints count, including exact contacts.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel.Bands

/-- In rotated coordinates stack i covers [z,z+1] × [v,v+height].
The four wall tests are the extreme coordinates of this rectangle.
The stacks are sorted by z with consecutive starts at least one apart. -/
structure StackLayout (W H c s : ℝ) where
  q : ℕ
  wide : q * s + c ≤ W
  tall : q * c + s ≤ H
  n : ℕ
  z : Fin n → ℝ
  v : Fin n → ℝ
  height : Fin n → ℕ
  limit : ∀ i, height i ≤ q
  spaced : Monotone fun i => z i - (i.val : ℝ)
  left : ∀ i, s * (v i + height i) ≤ c * z i
  right : ∀ i, c * (z i + 1) - s * v i ≤ W
  bottom : ∀ i, 0 ≤ s * z i + c * v i
  top : ∀ i, s * (z i + 1) + c * (v i + height i) ≤ H

namespace StackLayout

variable {W H c s : ℝ} (A : StackLayout W H c s)

/-- The common shift can be chosen before considering any of the heights. -/
private theorem shift (X : ℝ) :
    ∃ t : ℝ, ∀ i : Fin A.n, min (A.z i) (X - A.z i) ≤ i.val - t ∧
      i.val - t ≤ max (A.z i) (X - A.z i) := by
  let lo (i : Fin A.n) := min (A.z i) (X - A.z i) - i.val
  by_cases h : (Finset.univ : Finset (Fin A.n)).Nonempty
  · obtain ⟨j, _, hj⟩ := Finset.exists_max_image _ lo h
    refine ⟨-lo j, fun i => ⟨?_, ?_⟩⟩
    · linarith only [show min (A.z i) (X - A.z i) - i.val ≤ lo j from hj i (Finset.mem_univ _)]
    · unfold lo
      rcases le_total j i with ji | ij
      · linarith only [show A.z j - j.val ≤ A.z i - i.val from A.spaced ji,
          min_le_left (A.z j) (X - A.z j), le_max_left (A.z i) (X - A.z i)]
      · have cmp : (i.val : ℝ) ≤ j.val := by exact_mod_cast (show i.val ≤ j.val from ij)
        linarith only [cmp, min_le_left (A.z j) (X - A.z j), min_le_right (A.z j) (X - A.z j),
          le_max_left (A.z i) (X - A.z i), le_max_right (A.z i) (X - A.z i)]
  exact ⟨0, fun i => (h ⟨i, Finset.mem_univ i⟩).elim⟩

private theorem interval (cp : 0 < c) (sp : 0 < s) (unit : c ^ 2 + s ^ 2 = 1)
    (i : Fin A.n) {j : ℕ} (hj : j < A.height i) :
    ((j : ℝ) + 1) * (c * s) ≤ min (A.z i) (c * W + s * H - 1 - A.z i) := by
  have le : (j : ℝ) + 1 ≤ A.height i := by exact_mod_cast hj
  have step := mul_le_mul_of_nonneg_right le (mul_pos cp sp).le
  apply le_min
  · linarith only [step, mul_le_mul_of_nonneg_left (A.left i) cp.le,
      mul_nonneg sp.le (A.bottom i), congrArg (fun x => x * A.z i) unit]
  · linarith only [step, mul_le_mul_of_nonneg_left (A.right i) cp.le,
      mul_le_mul_of_nonneg_left (A.top i) sp.le, congrArg (fun x => x * (A.z i + 1)) unit]

/-- Count every tile once, at its level in its stack. -/
private theorem sum_levels :
    (∑ i, (A.height i : ℝ)) =
      ∑ j ∈ Finset.range A.q, ((Finset.univ.filter fun i => j < A.height i).card : ℝ) := by
  have each (i : Fin A.n) : (A.height i : ℝ) =
      ∑ j ∈ Finset.range A.q, if j < A.height i then (1 : ℝ) else 0 := by
    have sub : (Finset.range A.q).filter (fun j => j < A.height i) = Finset.range (A.height i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      exact and_iff_right_of_imp fun hj => hj.trans_le (A.limit i)
    rw [Finset.sum_boole, sub, Finset.card_range]
  simp_rw [each]
  rw [Finset.sum_comm]
  simp only [Finset.sum_boole]

/-- An upper bound on the actual count without imposing a lattice on the input. -/
theorem le_capacity (cp : 0 < c) (sp : 0 < s) (unit : c ^ 2 + s ^ 2 = 1) :
    ∃ B : StackBand W H c s, (∑ i, (A.height i : ℝ)) ≤ B.capacity := by
  let X := c * W + s * H - 1
  obtain ⟨t, ht⟩ := A.shift X
  let B : StackBand W H c s :=
    ⟨A.q, t, H - (A.q * c + s), sub_nonneg.mpr A.tall, by ring, A.wide⟩
  refine ⟨B, ?_⟩
  rw [A.sum_levels]
  unfold StackBand.capacity
  apply Finset.sum_le_sum
  intro j _
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (fun i => (i.val : ℤ))
  · intro i hi
    have step := A.interval cp sp unit i (Finset.mem_filter.mp hi).2
    obtain ⟨l, r⟩ := le_min_iff.mp step
    obtain ⟨lo, high⟩ := ht i
    have upper := high.trans (max_le (show A.z i ≤ X - ((j : ℝ) + 1) * (c * s) by
      unfold X; linarith only [r]) (by linarith only [l]))
    simp only [Finset.mem_coe, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
    change _ + t ≤ ((i.val : ℤ) : ℝ) ∧ ((i.val : ℤ) : ℝ) ≤ X - _ + t
    push_cast
    exact ⟨by linarith only [step.trans lo], by linarith only [upper]⟩
  · intro i _ j _ eq
    change (i.val : ℤ) = (j.val : ℤ) at eq
    exact Fin.ext (by exact_mod_cast eq)

end StackLayout
end SquarePacking.Goebel.Bands
