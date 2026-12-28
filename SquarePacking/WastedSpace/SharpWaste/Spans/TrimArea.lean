module

public import SquarePacking.WastedSpace.SharpWaste.Spans.BoardSchedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One exceptional set near the restart times

The two units at a start and the three units at a stop use the same
five-unit interval about the event. We cap its moving width by three
nominal widths, even beyond the actual lifetime.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging Restart

variable {e N : ℝ} (Y : Batch e N)

def eventStrip (D : System) (t : ℝ) (p : Restart.Piece) : Set Point :=
  {x | x.2 ∈ Icc (t - 3) (t + 2) ∧
    width D x.2 p.left p.right ≤ 3 * D.U ∧
    x.1 ∈ Icc (D.wall x.2 p.left) (D.wall x.2 p.right)}

theorem event_area (D : System) (cont : ∀ x, Continuous fun u => D.wall u x)
    (t : ℝ) (p : Restart.Piece) :
    MeasurableSet (eventStrip D t p) ∧
    volume (eventStrip D t p) ≤ ENNReal.ofReal (15 * D.U) := by
  have l := (cont p.left).comp (continuous_snd (X := ℝ))
  have r := (cont p.right).comp (continuous_snd (X := ℝ))
  have ms : MeasurableSet (eventStrip D t p) :=
    (measurable_snd measurableSet_Icc).inter ((measurableSet_le (r.sub l).measurable
      measurable_const).inter ((measurableSet_le l.measurable measurable_fst).inter
        (measurableSet_le measurable_fst r.measurable)))
  refine ⟨ms,?_⟩
  rw [Measure.volume_eq_prod,Measure.prod_apply_symm ms]
  let T := Icc (t - 3) (t + 2)
  apply le_trans (b := ∫⁻ u, T.indicator (fun _ => ENNReal.ofReal (3 * D.U)) u)
  · apply lintegral_mono
    intro u
    by_cases h : u ∈ T ∧ width D u p.left p.right ≤ 3 * D.U
    · rw [indicator_of_mem h.1]
      apply le_trans (measure_mono (show (fun x => (x,u)) ⁻¹' eventStrip D t p ⊆
        Icc (D.wall u p.left) (D.wall u p.right) from fun _ m => m.2.2))
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal h.2
    have empty : (fun x => (x,u)) ⁻¹' eventStrip D t p = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ m => h ⟨m.1,m.2.1⟩
    dsimp only
    rw [empty,measure_empty]
    exact bot_le
  have pu := D.up
  rw [lintegral_indicator (show MeasurableSet T from measurableSet_Icc),setLIntegral_const,
    Real.volume_Icc,← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (congrArg _ (by ring))

def trims := ⋃ i : Y.Slot, eventStrip Y.D (Y.events.get i.1).time (slotPiece Y i)

theorem slot_count : Fintype.card Y.Slot ≤ 5 * Y.events.length := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_comm] using
    (Finset.sum_le_sum (s := Finset.univ) fun i =>
      fun _ => Y.run.account.2 (Y.events.get i) (List.get_mem ..))

theorem trim_area (cont : ∀ x, Continuous fun u => Y.D.wall u x) (pn : 0 < N) (pe : 0 < e) :
    MeasurableSet (trims Y) ∧ volume (trims Y) ≤ ENNReal.ofReal (75 * Y.cost / (N * e)) := by
  have pu := Y.D.up
  refine ⟨MeasurableSet.iUnion (fun i => (event_area Y.D cont _ _).1),?_⟩
  apply (measure_iUnion_le _).trans
  rw [tsum_fintype]
  apply (Finset.sum_le_sum (fun i _ => (event_area Y.D cont _ _).2)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have count : (Fintype.card Y.Slot : ℝ) ≤ 5 * Y.events.length := by exact_mod_cast slot_count Y
  have cost : (Y.events.length : ℝ) * Y.D.B ≤ Y.cost := Y.run.account.1.trans_eq
    (reserve_chain Y.start.1 Y.order Y.start.2.1 Y.start.2.2).2
  rw [Y.trigger] at cost
  apply (mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ 15 * Y.D.U)).trans
  rw [le_div_iff₀ (by positivity : 0 < N * e)]
  linarith only [cost]

end SquarePacking.WastedSpace.SharpWaste.Spans
