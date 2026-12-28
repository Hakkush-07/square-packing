module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ChainExchange
public import SquarePacking.WastedSpace.SharpWaste.Gap.Ledger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Clock errors and telescoping widths on the same chain -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

variable {n : ℕ} {D g d : ℕ → Bool → ℝ} {cap err ε η : ℝ}

theorem ChainExchange.rescale (e : ChainExchange n D g d cap err) {q : ℝ} (nq : 0 ≤ q) :
    ChainExchange n (fun i j => q * D i j) (fun i j => q * g i j) (fun i j => q * d i j)
      (q * cap) (q * err) := by
  refine ⟨fun i j => mul_nonneg nq (e.positive i j),fun i j => mul_nonneg nq (e.deleted i j),
    ?_,fun j => ?_⟩
  · simp only [← mul_add,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left e.joint nq
  simp only [← mul_sub,abs_mul,abs_of_nonneg nq,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (e.signed j) nq

theorem ChainExchange.balance (e : ChainExchange n D g d cap err) (j : Bool) {H : ℝ}
    (ends : |D n j - D 0 j| ≤ H) :
    |(∑ i ∈ Finset.range n, g i j) - ∑ i ∈ Finset.range n, d i j| ≤ err + H := by
  have h := (Finset.abs_sum_le_sum_abs ..).trans (e.signed j)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    Finset.sum_range_sub (fun i => D i j)] at h
  exact (abs_sub_le_iff.mpr
    ⟨by linarith [abs_le.mp h,abs_le.mp ends],by linarith [abs_le.mp h,abs_le.mp ends]⟩)

/-- A gap has no integer and needs no clock test. The mismatch of the two
physical widths is still included in the estimate for the whole chain. -/
theorem clock_steps {A : Finset ℕ} {g d D : ℕ → ℝ}
    (sub : A ⊆ Finset.range n) (pos : ∀ i, 0 ≤ g i) (del : ∀ i, 0 ≤ d i) (ne : 0 ≤ η)
    (cost : ∑ i ∈ Finset.range n, |g i - d i - (D (i + 1) - D i)| ≤ err)
    (clock : ∀ i ∈ A, ∃ w : ℤ, |D (i + 1) - D i - (ε + w)| ≤ η) :
    ∃ s : ℕ → Step ε, (∀ i, (s i).gain = g i ∧ (s i).drop = d i ∧
      ((s i).turn.isSome = true ↔ i ∈ A)) ∧
      (∑ i ∈ Finset.range n, (s i).duration) = A.card * ε ∧
      ∑ i ∈ Finset.range n, (s i).error ≤ err + n * η := by
  let w := fun i => if hi : i ∈ A then some (clock i hi).choose else none
  let s : ℕ → Step ε := fun i => {
    gain := g i
    drop := d i
    error := |g i - d i - (D (i + 1) - D i)| + η
    turn := w i
    positive := pos i
    deleted := del i
    tolerance := add_nonneg (abs_nonneg _) ne
    phase := by
      intro z eq
      unfold w at eq
      split at eq
      next hi =>
        obtain rfl := Option.some.inj eq
        exact (abs_sub_le _ (D (i + 1) - D i) _).trans
          (add_le_add le_rfl (clock i hi).choose_spec)
      contradiction }
  have some' (i) : (s i).turn.isSome = true ↔ i ∈ A := by
    by_cases hi : i ∈ A <;> simp [s,w,hi]
  refine ⟨s,fun i => ⟨rfl,rfl,some' i⟩,?_,?_⟩
  · simp_rw [Step.duration,some']
    rw [← Finset.sum_filter,show (Finset.range n).filter (· ∈ A) = A by
      ext i; exact Finset.mem_filter.trans (and_iff_right_of_imp (fun hi => sub hi)),
      Finset.sum_const,nsmul_eq_mul]
  simp only [s,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_range]
  exact add_le_add cost le_rfl

end SquarePacking.WastedSpace.SharpWaste.Gap
