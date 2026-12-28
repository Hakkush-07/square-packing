module

public import SquarePacking.WastedSpace.SharpWaste.Gap.SignedSteps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reserving the opposite span by its reversed clock -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

variable {n : ℕ} {D g d : ℕ → Bool → ℝ} {cap err ε η H : ℝ}

/-- Each timed step requires an increase up to its error and the
price of a negative turn. The latter can be paid by 2ε times the
entire withdrawal budget. -/
theorem clock_demand {g d D : ℕ → ℝ} {A : Finset ℕ} (sub : A ⊆ Finset.range n)
    (pos : ∀ i, 0 ≤ g i) (del : ∀ i, 0 ≤ d i)
    (pe : 0 ≤ ε) (small : ε ≤ 1 / 2) (ne : 0 ≤ η)
    (cost : ∑ i ∈ Finset.range n, |g i - d i - (D (i + 1) - D i)| ≤ err)
    (clock : ∀ i ∈ A, ∃ w : ℤ, |D (i + 1) - D i - (ε + w)| ≤ η) :
    A.card * ε ≤ (∑ i ∈ Finset.range n, g i) +
      2 * ε * (∑ i ∈ Finset.range n, d i) + 2 * (err + n * η) := by
  obtain ⟨s,eq,time,noise⟩ := clock_steps sub pos del ne cost clock
  have pay := Finset.sum_le_sum (s := Finset.range n) fun i _ =>
    (le_add_of_nonneg_left (s i).nonneg).trans ((s i).charge pe small)
  simp only [(fun i => (eq i).1),(fun i => (eq i).2.1),Finset.sum_add_distrib,
    ← Finset.mul_sum,time] at pay
  linarith only [pay,noise]

def shareBound (cap err H ε η : ℝ) (n m : ℕ) :=
  cap / 2 - m * ε + 2 * ε * cap + 2 * (err + n * η) + err + H

/-- The clock on the opposite span gives the reserve. No assumption
about the share of variation belonging to either span is used. -/
theorem ChainExchange.share (e : ChainExchange n D g d cap err) {A : Finset ℕ}
    (sub : A ⊆ Finset.range n) (side : Bool) (pe : 0 ≤ ε) (small : ε ≤ 1 / 2)
    (ne : 0 ≤ η) (ends : ∀ j, |D n j - D 0 j| ≤ H)
    (back : ∀ i ∈ A, ∃ w : ℤ, |D i (!side) - D (i + 1) (!side) - (ε + w)| ≤ η) :
    let B := shareBound cap err H ε η n A.card
    (∑ i ∈ Finset.range n, g i side) ≤ B ∧
    (∑ i ∈ Finset.range n, d i side) ≤ B ∧
    (∑ i ∈ Finset.range n, (g i side + d i side)) ≤ 2 * B := by
  have demand := clock_demand (D := fun i => -D i (!side)) sub
    (fun i => e.deleted i (!side)) (fun i => e.positive i (!side)) pe small ne (err := err)
    (by
      apply le_trans _ (e.signed (!side))
      apply Finset.sum_le_sum
      intro i _
      rw [← abs_neg]
      apply le_of_eq
      congr 1
      ring)
    (by simpa only [neg_sub_neg] using back)
  let I := Finset.range n
  have totals : (∑ i ∈ I, g i side) + (∑ i ∈ I, d i side) +
      ((∑ i ∈ I, g i (!side)) + ∑ i ∈ I, d i (!side)) ≤ cap := by
    have joint := e.joint
    rw [Finset.sum_comm,Fintype.sum_bool,Finset.sum_add_distrib,Finset.sum_add_distrib] at joint
    cases side
    · rw [add_comm]
      exact joint
    exact joint
  have ng (j) := Finset.sum_nonneg (s := I) (fun i _ => e.positive i j)
  have nd (j) := Finset.sum_nonneg (s := I) (fun i _ => e.deleted i j)
  have enough : (∑ i ∈ I, g i (!side)) ≤ cap := by
    linarith only [totals,ng side,nd side,nd (!side)]
  have cost := mul_le_mul_of_nonneg_left enough (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) pe)
  have primary := abs_le.mp (e.balance side (ends side))
  have other := abs_le.mp (e.balance (!side) (ends (!side)))
  dsimp only [shareBound]
  rw [Finset.sum_add_distrib]
  refine ⟨?_,?_,?_⟩ <;> linarith only [primary,other,demand,totals,cost]

end SquarePacking.WastedSpace.SharpWaste.Gap
