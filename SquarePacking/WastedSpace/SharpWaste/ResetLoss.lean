module

public import SquarePacking.WastedSpace.SharpWaste.SweptCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The sum of jumps at all internal resets

A reset stops two pieces and starts at most three. Each end can be
charged on any live section, including a trimmed section. Charge at
most 2Ke per unit of width. No estimate divides by an individual
piece's cost.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

namespace Restart

private theorem sum_bound {α : Type*} (xs : List α) (f : α → ℝ) {M : ℝ}
    (h : ∀ x ∈ xs, f x ≤ M) : (xs.map f).sum ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact add_le_add (ih (fun y hy => h y (List.mem_cons_of_mem _ hy))) (h x (by simp))

def loss (es : List Event) (charge : Event → Piece → ℝ) : ℝ :=
  (es.map fun ev => (ev.ends.map (charge ev)).sum).sum

/-- The bound allows separate charges for the two ends of a piece.
The two cuts of a very short piece may also be counted in full. -/
theorem reset_loss {D : System} {ps : List Piece} {es : List Event}
    {s a b : ℝ} (start : fresh D s a b ps) (st : s ≤ D.finish) (run : Schedule D s ps es)
    {K e N : ℝ} (hk : 0 ≤ K) (he : 0 < e) (hn : 0 < N) (budget : D.B = N * (e * D.U))
    (charge : Event → Piece → ℝ)
    (cap : ∀ ev ∈ es, ∀ p ∈ ev.ends, ∃ t, live D t p ∧
      charge ev p ≤ 2 * K * e * width D t p.left p.right) :
    loss es charge ≤ 25 * K * D.cost a b s D.finish / N := by
  have hu := D.up
  have hK : 0 ≤ 2 * K * e := by positivity
  have count := run.account.1.trans_eq (reserve_chain start.1 st start.2.1 start.2.2).2
  rw [budget] at count
  have one (ev) (h : ev ∈ es) :
      (ev.ends.map (charge ev)).sum ≤ 25 * K * (e * D.U) := by
    have endCost (p) (hp : p ∈ ev.ends) : charge ev p ≤ 5 * K * (e * D.U) := by
      obtain ⟨t, good, bound⟩ := cap ev h p hp
      apply bound.trans
      exact (mul_le_mul_of_nonneg_left (live_width good).2 hK).trans
        (by linarith only [show 0 ≤ K * e * D.U by positivity])
    have few : (ev.ends.length : ℝ) ≤ 5 := by exact_mod_cast run.account.2 ev h
    exact (sum_bound ev.ends (charge ev) endCost).trans
      ((mul_le_mul_of_nonneg_right few (by positivity)).trans_eq (by ring))
  apply (sum_bound es _ one).trans
  rw [le_div_iff₀ hn]
  linarith only [mul_le_mul_of_nonneg_left count hk]

/-- Restart and charge the flow itself, with the cost of every triggering
interval paid out of the original spatial integral. -/
theorem flow_partition (v w : Point → ℝ) {s : ℝ} (F : TransverseFlow v s)
    (hv : ContDiff ℝ 1 v) (hw : Continuous w) (iw : Integrable w) (nw : ∀ p, 0 ≤ w p)
    {C U e N r a b : ℝ} (hc : 0 ≤ C) (grad : ∀ p, |transverseDerivative v p| ≤ C * w p)
    (hu : 0 < U) (he : 0 < e) (hn : 0 < N) (small : C * (N * (e * U)) ≤ U / 4)
    (st : s ≤ r) (n : ℕ) (init : b - a = n * U)
    (wide : ∀ t ∈ Icc s r, 3 * U ≤ F.position t b - F.position t a) :
    let D := flowSystem F hv hw nw hc grad hu (mul_pos hn (mul_pos he hu)) small r
    ∃ ps es, fresh D s a b ps ∧ ps.length = n ∧ Schedule D s ps es ∧
      es.length * (N * (e * U)) ≤ (∫ p, w p) ∧
      ∀ {K : ℝ}, 0 ≤ K → ∀ charge : Event → Piece → ℝ,
      (∀ ev ∈ es, ∀ p ∈ ev.ends, ∃ t, live D t p ∧
        charge ev p ≤ 2 * K * e * (F.position t p.right - F.position t p.left)) →
      loss es charge ≤ 25 * K * (∫ p, w p) / N := by
  intro D
  have eq : width D s a b = n * D.U := by
    change F.position s b - F.position s a = n * U
    rw [F.initial, F.initial, init]
  obtain ⟨ps, es, first, len, run, count, _⟩ := partition_exists D st n eq wide
  have ab : a ≤ b := (reserve_chain first.1 st first.2.1 first.2.2).1
  have cost : D.cost a b s D.finish ≤ (∫ p, w p) := swept_total F hw iw nw ab st
  refine ⟨ps, es, first, len, run, count.trans cost, ?_⟩
  intro K hk charge cap
  apply (reset_loss first st run hk he hn rfl charge cap).trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cost (by positivity)) hn.le

end Restart

end SquarePacking.WastedSpace.SharpWaste
