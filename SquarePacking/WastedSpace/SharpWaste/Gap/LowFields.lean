module

public import SquarePacking.WastedSpace.SharpWaste.Gap.LowWindow
public import SquarePacking.WastedSpace.SharpWaste.Gap.ZeroCost
import Mathlib.Tactic.Linarith

/-! # The two truncated fields vanish on low neighborhoods -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Spans Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q σ S η b : ℝ} {j : Bool}

/-- A fixed buffer in addition to the tube width suffices. The cut in the
short comparison is applied after patching, so this estimate covers
opposite launch signs and arbitrary nonnegative floors. -/
theorem RunBudget.low_fields (budget : RunBudget f R p q S σ η)
    (hl : 0 ≤ L) (hp : 0 < δ) (cap : δ ≤ slopeCutoffAngle)
    (nb : 0 ≤ b) (bd : b ≤ δ) (sb : 3 * b ≤ q * (1 / x ^ 6))
    (sep : 2 * (q * (1 / x ^ 6)) < p) (j : Bool) (z : Point)
    (low : lowNear P.pinwheelCompletion b (3 * x ^ 2 + 2) z) :
    longField f R j p (q * (1 / x ^ 6)) (1 / x ^ 7) z = 0 ∧
    restartField (windows f) R (long f) (axis j) p (q * (1 / x ^ 6)) z = 0 := by
  classical
  let y := (axis j).physical.symm z
  let T := windows f
  have hd := P.pinwheelCompletion_disjoint hl hl
  have hs : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at cap; linarith [Real.pi_pos]
  have slow : 2 * δ ≤ 1 := by unfold slopeCutoffAngle at cap; linarith [Real.pi_le_four]
  have wide := budget.widths
  obtain ⟨_,_,adj,⟨⟨_,_,ready⟩,_,pieces,_⟩,_,_,_,_,hx,_⟩ := budget
  have cost (i : Index f) (ax : (T i).d = axis j) (ht : y.2 ∈ Icc (R i).first (R i).last)
      (hy : y.1 ∈ strip (T i) y.2) :
      |patched (R i).centers (T i).discrepancy y.2 - (|0 - (T i).slope|)| ≤ 3 * b := by
    obtain ⟨_,_,good⟩ := ready i
    apply patched_low
    apply nearby_means good hd hp hs slow nb bd ht hy (wide i _ ht)
    change lowNear _ _ _ ((T i).d.physical y)
    rwa [ax,show (axis j).physical y = z from (axis j).physical.apply_symm_apply z]
  have nq : 0 ≤ q * (1 / x ^ 6) := by linarith
  have first : longReading f R j (1 / x ^ 7) y ≤ q * (1 / x ^ 6) := by
    by_cases has : ∃ i, live f R j y i
    · obtain ⟨i,hi⟩ := has
      let Q := (f j).large i
      let a : Index f := ⟨j,.inl i⟩
      have bound := cost a ((f j).retained.tube i).axis hi.1 hi.2
      change |patched (R a).centers Q.discrepancy y.2 - (|0 - Q.slope|)| ≤ 3 * b at bound
      have slope : Q.slope = 0 := ((f j).retained.tube i).slope
      rw [slope,sub_zero,abs_zero,sub_zero] at bound
      obtain ⟨_,_,good⟩ := ready a
      have floor : 0 ≤ Q.floor / Q.M := div_nonneg good.floor good.weight.pos.le
      rw [reading_eq adj hi]
      have nx : 0 ≤ 1 / x ^ 7 := by have := zero_lt_one.trans_le hx; positivity
      apply max_le _ nq
      apply (sub_le_self _ nx).trans
      apply max_le _ nq
      exact (sub_le_self _ floor).trans
        ((le_abs_self _).trans (bound.trans sb))
    have eq : longReading f R j (1 / x ^ 7) y = 0 :=
      Finset.sum_eq_zero fun i _ => ite_eq_right (not_exists.mp has i)
    exact eq.trans_le nq
  have second : rowSignal f R j y.2 y.1 ≤ q * (1 / x ^ 6) := by
    by_cases nz : rowSignal f R j y.2 y.1 = 0
    · exact nz.trans_le nq
    obtain ⟨i,hi,ht,hz⟩ := active_strip (z := y) nz
    have eq := (pieces j).value_eq (z := y) hi ht hz
    have bound := cost i (mem_short.mp hi).1 ht hz
    obtain ⟨a,rfl⟩ := of_short_index f hi
    obtain ⟨_,_,data⟩ := (f j).launch a
    let Q := (f j).short a
    let V := R ⟨j,.inr a⟩
    have tr : Q.transform = compareAt (2 * k * (1 / x ^ 6)) Q.slope (Q.floor / Q.M) := by
      rw [show Q.slope = _ from data.slope]
      exact data.transform
    apply le_trans eq.le
    change Q.value V y.2 ≤ _
    rw [Tube.value_comparison tr]
    have small := (comparison_lipschitz (2 * k * (1 / x ^ 6)) Q.slope (Q.floor / Q.M)
      (patched V.centers Q.discrepancy y.2) |0 - Q.slope|).trans (bound.trans sb)
    have le := comparison_upper (2 * k * (1 / x ^ 6)) Q.slope (Q.floor / Q.M) 0
    rw [abs_zero] at le
    linarith only [le,(abs_le.mp small).2]
  exact ⟨mul_eq_zero_of_right _ (truncate_low sep first),
    mul_eq_zero_of_right _ (truncate_low sep second)⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
