module

public import SquarePacking.WastedSpace.Transition.MatchedSpans
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Combining both directions, including arbitrarily small wrapped populations -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste SharpWaste.Spans Charging Real

/-- A direction below the sampling threshold can be paid for without
selecting a line. Choose z large, then β small, then the price error e. -/
theorem extend_spans {p B T β z e : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (nb : 0 ≤ B) (nt : 0 ≤ T) (pb : 0 < β) (pz : 0 < z) (ne : 0 ≤ e)
    (test : β ≤ p → Transition.Spans p (B + 2 * e) T) :
    Transition.Spans p (B + 2 * e + 2 * β * z ^ 2) (T + 16 * √2 / z ^ 3) := by
  refine ⟨hp, by positivity, by positivity, ?_⟩
  intro s ps cost
  by_cases big : β ≤ p
  · exact ((test big).compare s ps
      ((le_add_of_nonneg_right (by positivity)).trans_lt cost)).trans
        (le_add_of_nonneg_right (by positivity))
  have lt : z ^ 2 < s := by
    by_contra! h
    have bound := mul_le_mul (mul_le_mul_of_nonneg_left (le_of_not_ge big)
      (by norm_num : (0 : ℝ) ≤ 2)) h ps.le (by positivity)
    linarith
  have root := (Real.le_sqrt pz.le ps.le).mpr lt.le
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ pz.le root 3)).trans (le_add_of_nonneg_left nt)

variable {α : Type*} [Fintype α] {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    (Q : α → Tube tile δ) (R : α → Work) (long full : α → Bool)
    (W μ : ℝ) (ν : α → Measure ℝ)

/-- Only full windows pay for low angles. High angles are charged
on every long window. Restarted pieces retain their own return costs. -/
def reducedSix :=
  baseCost Q R full W μ .vertical + baseCost Q R full W μ .horizontal +
  peakCost Q R long W μ .horizontal + peakCost Q R long W μ .vertical +
  returnCost Q R long ν .vertical + returnCost Q R long ν .horizontal

theorem reduced_le_six (smaller : ∀ d, baseCost Q R full W μ d ≤ baseCost Q R long W μ d) :
    reducedSix Q R long full W μ ν ≤ six Q R long W μ ν := by
  rw [reducedSix, six_eq]
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (smaller _) (smaller _)) le_rfl) le_rfl) le_rfl) le_rfl

/-- Apply the two comparisons to the very same six costs. The budget
uses one copy of their sum and a small allowance per axis. -/
theorem joint_spans {n : ℕ} {L E β z e t : ℝ} (P : Packing (Fin n) L L)
    (hl : 0 < L) (pb : 0 < β) (pz : 0 < z) (ne : 0 ≤ e) (pt : 0 < t) (ut : t ≤ 1)
    (fin : reducedSix Q R long full W μ ν / ENNReal.ofReal E ≠ ∞)
    (test : ∀ d, β ≤ fraction P d → Transition.Spans (fraction P d)
      (normalized E (baseCost Q R full W μ d) + 2 * e)
      (normalized E (peakCost Q R long W μ d + returnCost Q R long ν d) / t)) :
    ∃ B T U V : ℝ,
      Transition.Spans (fraction P .horizontal) B T ∧
      Transition.Spans (fraction P .vertical) U V ∧
      B + T + U + V ≤ normalized E (reducedSix Q R long full W μ ν) / t +
        2 * (2 * e + 2 * β * z ^ 2 + 16 * √2 / z ^ 3) := by
  let b := baseCost Q R full W μ
  let a := fun d => peakCost Q R long W μ d + returnCost Q R long ν d
  have axis (d : TransportDirection) := extend_spans (fraction_bounds P d hl).1
    (show 0 ≤ normalized E (b d) from ENNReal.toReal_nonneg)
    (div_nonneg (show 0 ≤ normalized E (a d) from ENNReal.toReal_nonneg) pt.le)
    pb pz ne (test d)
  refine ⟨_, _, _, _, axis .horizontal, axis .vertical, ?_⟩
  have total : (b .horizontal + a .horizontal) + (b .vertical + a .vertical) ≤
      reducedSix Q R long full W μ ν := by
    rw [reducedSix]
    unfold b a
    exact le_of_eq (by ac_rfl)
  have split := normal_sum total fin
  have pieces := ne_top_of_le_ne_top fin (ENNReal.div_le_div_right total (ENNReal.ofReal E))
  rw [← ENNReal.div_add_div_same, ENNReal.add_ne_top] at pieces
  have sum := (add_le_add (normal_sum le_rfl pieces.1) (normal_sum le_rfl pieces.2)).trans split
  have scale (d : TransportDirection) : normalized E (b d) ≤ normalized E (b d) / t :=
    le_div_self ENNReal.toReal_nonneg pt ut
  have bound := div_le_div_of_nonneg_right sum pt.le
  simp only [add_div] at bound
  linarith only [bound, scale .horizontal, scale .vertical]

end SquarePacking.WastedSpace.Transition
