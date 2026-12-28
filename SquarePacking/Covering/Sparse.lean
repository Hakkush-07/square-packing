module

public import SquarePacking.Covering.Sparse.Bounded
public import SquarePacking.Covering.Upright
public import Mathlib.Analysis.Asymptotics.Defs

/-! # The order of the minimum common list length

Count the nonzero orientations of one list shared by all the required
boards. The same proof works for integer sides, real sides, and any
family between them. Use an actual least element so there is no
convention for an impossible target in the statement.
-/

@[expose] public section
noncomputable section

open Filter Asymptotics Set

namespace SquarePacking.Covering.Sparse

def counts (C : ℝ) (sides : Set ℝ) : Set ℕ :=
  {n | ∃ Θ : Finset Real.Angle, 0 ∉ Θ ∧ Θ.card = n ∧
    ∀ L ∈ sides, saving L (withUpright Θ) ≤ C}

def integerSides (N : ℕ) : Set ℝ := (fun k : ℕ => (k : ℝ)) '' Icc 1 N

variable {A C : ℝ} {N : ℕ} {sides : Set ℝ}

theorem witness (ha : 1 ≤ A) (est : Estimates A) (hc : ceiling A ≤ C)
    (upper : sides ⊆ Ioc 0 (N : ℝ)) : (angles N).card ∈ counts C sides :=
  ⟨angles N, upright_not_mem N, rfl, fun _ h =>
    (simultaneous ha est (upper h).1 (upper h).2).trans hc⟩

/-- Finite bounds on any attained minimum, with the integer obstruction
on the left and the common real-side construction on the right. -/
theorem sandwich (ha : 1 ≤ A) (est : Estimates A) (hc : ceiling A ≤ C)
    (hN : 2 ≤ N) (lower : integerSides N ⊆ sides) (upper : sides ⊆ Ioc 0 (N : ℝ))
    {m : ℕ} (best : IsLeast (counts C sides) m) :
    Real.log (Real.log N) < m * Real.log 2 + Real.log (Real.log (33 * (⌈C⌉₊ : ℝ) ^ 2)) ∧
    (m : ℝ) ≤ 38 * (1 + logCount N) := by
  refine ⟨?_, (Nat.cast_le.mpr (best.2 (witness ha est hc upper))).trans (angles_card hN)⟩
  obtain ⟨Θ, _, rfl, works⟩ := best.1
  have pos : 0 < C := lt_of_lt_of_le zero_lt_one ((ceiling_ge_one ha).trans hc)
  exact list_size_lower Θ (Nat.ceil_pos.mpr pos) hN (fun k hk h =>
    (works k (lower ⟨k, ⟨hk, h⟩, rfl⟩)).trans (Nat.le_ceil _))

theorem order (ha : 1 ≤ A) (est : Estimates A) (hc : ceiling A ≤ C)
    (S : ℕ → Set ℝ) (lower : ∀ N, integerSides N ⊆ S N)
    (upper : ∀ N, S N ⊆ Ioc 0 (N : ℝ)) :
    ∃ m : ℕ → ℕ, (∀ N, IsLeast (counts C (S N)) (m N)) ∧
      (fun N => (m N : ℝ)) =Θ[atTop] (fun N : ℕ => Real.log (Real.log N)) := by
  let m (N : ℕ) := sInf (counts C (S N))
  have best (N : ℕ) : IsLeast (counts C (S N)) (m N) :=
    ⟨Nat.sInf_mem ⟨_, witness ha est hc (upper N)⟩, fun _ h => Nat.sInf_le h⟩
  have bounds (N : ℕ) (hN : 2 ≤ N) := sandwich ha est hc hN (lower N) (upper N) (best N)
  have growth : Tendsto (fun N : ℕ => Real.log (Real.log N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have two := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have base := Real.log_pos (show (1 : ℝ) < 17 / 16 by norm_num)
  refine ⟨m, best, ?_, ?_⟩
  · apply IsBigO.of_bound (114 / Real.log (17 / 16))
    filter_upwards [eventually_ge_atTop 2,
      growth.eventually (eventually_ge_atTop (Real.log (17 / 16))),
      growth.eventually (eventually_ge_atTop (-Real.log (Real.log 2)))] with N hN h₁ h₂
    have pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N from hN))
    change Real.log (17 / 16) ≤ Real.log (Real.log N) at h₁
    change -Real.log (Real.log 2) ≤ Real.log (Real.log N) at h₂
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (base.le.trans h₁)]
    refine (bounds N hN).2.trans ?_
    rw [logCount, Real.log_div pos.ne' two.ne']
    field_simp
    linarith
  · apply IsBigO.of_bound (2 * Real.log 2)
    let B := Real.log (Real.log (33 * (⌈C⌉₊ : ℝ) ^ 2))
    filter_upwards [eventually_ge_atTop 2, growth.eventually (eventually_ge_atTop 0),
      growth.eventually (eventually_ge_atTop (2 * B))] with N hN nn big
    rw [Real.norm_of_nonneg nn, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    change 2 * B ≤ Real.log (Real.log N) at big
    unfold B at big
    linarith only [big, (bounds N hN).1]

theorem integer_order (ha : 1 ≤ A) (est : Estimates A) (hc : ceiling A ≤ C) :
    ∃ m : ℕ → ℕ, (∀ N, IsLeast (counts C (integerSides N)) (m N)) ∧
      (fun N => (m N : ℝ)) =Θ[atTop] (fun N : ℕ => Real.log (Real.log N)) := by
  refine order ha est hc _ (fun _ => Subset.rfl) ?_
  rintro N _ ⟨k, ⟨lo, hi⟩, rfl⟩
  exact ⟨Nat.cast_pos.mpr lo, Nat.cast_le.mpr hi⟩

/-- Allow all positive real sides through N, using one common finite list. -/
theorem real_order (ha : 1 ≤ A) (est : Estimates A) (hc : ceiling A ≤ C) :
    ∃ m : ℕ → ℕ, (∀ N : ℕ, IsLeast (counts C (Ioc 0 (N : ℝ))) (m N)) ∧
      (fun N => (m N : ℝ)) =Θ[atTop] (fun N : ℕ => Real.log (Real.log N)) := by
  refine order ha est hc _ ?_ (fun _ => Subset.rfl)
  rintro N _ ⟨k, ⟨lo, hi⟩, rfl⟩
  exact ⟨Nat.cast_pos.mpr lo, Nat.cast_le.mpr hi⟩

/-- An empty tilt list works exactly up to this horizon. It suffices
that the requested sides include N and do not exceed it. -/
theorem zero_iff (hN : 1 ≤ N) (last : (N : ℝ) ∈ sides) (upper : sides ⊆ Ioc 0 (N : ℝ)) :
    0 ∈ counts C sides ↔ 2 * (N : ℝ) - 1 ≤ C := by
  have empty : withUpright ∅ = {0} := by simp [withUpright]
  constructor
  · rintro ⟨Θ, _, size, works⟩
    have h := works _ last
    rw [Finset.card_eq_zero.mp size, empty, upright_integer hN] at h
    exact h
  · intro h
    refine ⟨∅, by simp, rfl, fun L hL => ?_⟩
    rw [empty]
    exact (upright_through (upper hL).1 (upper hL).2).trans h

end SquarePacking.Covering.Sparse
