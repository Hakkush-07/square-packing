module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Exterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging the internal ends to the actual restart schedules

A slot is an occurrence in a list of ends. Neither events nor
pieces need to be distinct as values. Different schedules may
use different systems and material coordinates.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

open Restart

structure Batch (e N : ℝ) where
  D : System
  s : ℝ
  a : ℝ
  b : ℝ
  initial : List Restart.Piece
  events : List Event
  start : fresh D s a b initial
  order : s ≤ D.finish
  run : Schedule D s initial events
  trigger : D.B = N * (e * D.U)
  time : Event → Restart.Piece → ℝ
  active : ∀ ev ∈ events, ∀ p ∈ ev.ends, live D (time ev p) p

namespace Batch

variable {e N K : ℝ} (Y : Batch e N)

def cost := Y.D.cost Y.a Y.b Y.s Y.D.finish

abbrev Slot := (j : Fin Y.events.length) × Fin (Y.events.get j).ends.length

def span (z : Y.Slot) :=
  let ev := Y.events.get z.1
  let p := ev.ends.get z.2
  width Y.D (Y.time ev p) p.left p.right

private theorem sum_get {α : Type*} (xs : List α) (f : α → ℝ) :
    (∑ i, f (xs.get i)) = (xs.map f).sum := by
  rw [← List.sum_ofFn,← Function.comp_def f xs.get,← List.map_ofFn,List.ofFn_get]

theorem slots (hk : 0 ≤ K) (he : 0 < e) (hn : 0 < N) :
    (∑ z : Y.Slot, ENNReal.ofReal (2 * K * e * Y.span z)) ≤
      ENNReal.ofReal (25 * K * Y.cost / N) := by
  let pay (ev : Event) (p : Restart.Piece) := 2 * K * e * width Y.D (Y.time ev p) p.left p.right
  have cap (ev : Event) (h : ev ∈ Y.events) (p : Restart.Piece) (hp : p ∈ ev.ends) :
      0 ≤ pay ev p := mul_nonneg (by positivity)
    (sub_nonneg.mpr ((Y.D.wall _).monotone (Y.active ev h p hp).1.le))
  have nn (z : Y.Slot) (_ : z ∈ Finset.univ) : 0 ≤ 2 * K * e * Y.span z :=
    cap _ (List.get_mem ..) _ (List.get_mem ..)
  rw [← ENNReal.ofReal_sum_of_nonneg nn,Fintype.sum_sigma]
  apply ENNReal.ofReal_le_ofReal
  have eq : (∑ j : Fin Y.events.length, ∑ k : Fin (Y.events.get j).ends.length,
      2 * K * e * Y.span ⟨j,k⟩) = loss Y.events pay := by
    rw [loss,← sum_get]
    apply Finset.sum_congr rfl
    intro j _
    exact sum_get _ (pay (Y.events.get j))
  rw [eq]
  exact reset_loss Y.start Y.order Y.run hk he hn Y.trigger pay fun ev h p hp =>
    ⟨_,Y.active ev h p hp,le_rfl⟩

end Batch

theorem reset_slots {α β : Type*} [Fintype α] [Fintype β] {e N C K : ℝ}
    (Y : β → Batch e N) (cost : (∑ j, (Y j).cost) ≤ C)
    (hk : 0 ≤ K) (he : 0 < e) (hn : 0 < N)
    (g : α → ℝ≥0∞) (slot : α ↪ (j : β) × (Y j).Slot)
    (le : ∀ i, g i ≤ ENNReal.ofReal (2 * K * e * (Y (slot i).1).span (slot i).2)) :
    (∑ i, g i) ≤ ENNReal.ofReal (25 * K * C / N) := by
  classical
  let f (z : (j : β) × (Y j).Slot) := ENNReal.ofReal (2 * K * e * (Y z.1).span z.2)
  have sub : (∑ i, g i) ≤ ∑ z, f z := by
    apply (Finset.sum_le_sum fun i _ => le i).trans
    change (∑ i, f (slot i)) ≤ _
    rw [← Finset.sum_map]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  apply sub.trans
  rw [Fintype.sum_sigma]
  apply (Finset.sum_le_sum fun j _ => (Y j).slots hk he hn).trans
  have nn (j) (_ : j ∈ Finset.univ) : 0 ≤ 25 * K * (Y j).cost / N := by
    let b := Y j
    have u := b.run.account.1.trans_eq
      (reserve_chain b.start.1 b.order b.start.2.1 b.start.2.2).2
    have p : 0 ≤ (Y j).cost := (mul_nonneg (Nat.cast_nonneg _) b.D.bp.le).trans u
    positivity
  rw [← ENNReal.ofReal_sum_of_nonneg nn,← Finset.sum_div,← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left cost (by positivity)) hn.le)

end SquarePacking.WastedSpace.SharpWaste.Charging
