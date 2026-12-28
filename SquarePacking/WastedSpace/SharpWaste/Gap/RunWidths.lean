module

public import SquarePacking.WastedSpace.SharpWaste.Gap.SpanSnapshot
public import SquarePacking.WastedSpace.SharpWaste.Gap.RunBand
import Mathlib.Tactic.Linarith

/-! # Length of the interval and width of the actual high tiles -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans ThreeAngles Real
open scoped Interval

variable {n : ℕ} {L cut τ c p s : ℝ} {P : Packing (Fin n) L L}
    {d : TransportDirection} {v : Point → ℝ} {G : TransverseFlow v s}

/-- The high tiles are counted in the original abscissa. -/
theorem measured_width (P : Packing (Fin n) L L) (d : TransportDirection)
    (G : TransverseFlow v s) (p cut c : ℝ) (side : Bool) :
    let U := {x ∈ spanInterval L cut side | high P d p (move G cut x c, x) = 1}
    MeasurableSet U ∧ volume U = ENNReal.ofReal (spanWidth P d G p cut side c) := by
  intro U
  let g := fun x => high P d p (move G cut x c, x)
  let S := {x | g x = 1}
  have m : Measurable g := (high_measurable P d p).comp
    (((G.continuous_trajectory (G.label (c,cut))).prodMk continuous_id').measurable)
  have ms : MeasurableSet S := measurableSet_eq_fun m measurable_const
  have sub : U ⊆ spanInterval L cut side := fun _ h => h.1
  have mu : MeasurableSet U := measurableSet_uIcc.inter ms
  have ne : volume U ≠ ∞ := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono sub)
  have e : g = S.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases a : x ∈ S
    · rw [indicator_of_mem a]
      exact a
    rw [indicator_of_notMem a]
    change g x ≠ 1 at a
    unfold g high highBit at a ⊢
    split
    · exact (a (ite_eq_left ‹_›)).elim
    rfl
  refine ⟨mu,?_⟩
  change volume U = ENNReal.ofReal (∫ x in spanInterval L cut side, g x)
  rw [e,setIntegral_indicator ms,setIntegral_const,smul_eq_mul,mul_one]
  exact (ENNReal.ofReal_toReal ne).symm

def WidthMatch {L cut τ : ℝ} (A : Snapshot L cut τ) (D : Bool → ℝ) :=
  ∀ side, volume (A.run side) ≤ ENNReal.ofReal (D side) + ENNReal.ofReal τ ∧
    ENNReal.ofReal (D side) ≤ volume (A.run side) + ENNReal.ofReal τ

theorem match_widths {A : Snapshot L cut τ} (pp : 0 < p) (hy : cut ∈ Icc 0 L)
    (lo : ∀ x ∈ A.run false, x < cut) (hi : ∀ x ∈ A.run true, cut < x)
    (agree : A.Reads 1 (fun x => high P d p (move G cut x c, x))) :
    WidthMatch A (fun side => spanWidth P d G p cut side c) := by
  intro side
  let U := {x ∈ spanInterval L cut side | high P d p (move G cut x c, x) = 1}
  have members (x) (m : x ∈ A.run side) : x ∈ Icc 0 L ∧ x ∈ spanInterval L cut side := by
    cases side
    · rw [spanInterval,uIcc_of_ge (remote_order hy).1]
      exact ⟨⟨(A.below m).1,(A.below m).2.trans hy.2⟩,
        (show (-5 : ℝ) ≤ 0 by norm_num).trans (A.below m).1,(A.below m).2⟩
    rw [spanInterval,uIcc_of_le (remote_order hy).2]
    exact ⟨⟨hy.1.trans (A.above m).1,(A.above m).2⟩,
      (A.above m).1,(A.above m).2.trans (show L ≤ L + 5 by linarith)⟩
  have first : A.run side ⊆ U ∪ A.bad := by
    intro x m
    by_cases o : x ∈ A.bad
    · exact .inr o
    have r : x ∈ A.run false ∪ A.run true := by
      cases side
      · exact .inl m
      exact .inr m
    exact .inl ⟨(members x m).2,(agree x (members x m).1 o).trans (indicator_of_mem r _)⟩
  have last : U ⊆ A.run side ∪ A.bad := by
    intro x m
    by_cases o : x ∈ A.bad
    · exact .inr o
    have mem := (high_mem pp m.2).1.2
    have either : x ∈ A.run false ∪ A.run true := by
      by_contra neg
      have eq := (agree x mem o).symm.trans m.2
      rw [indicator_of_notMem neg] at eq
      exact zero_ne_one eq
    have hit := m.1
    left
    cases side
    · rw [spanInterval,uIcc_of_ge (remote_order hy).1] at hit
      exact either.resolve_right (fun q => (hi x q).not_ge hit.2)
    rw [spanInterval,uIcc_of_le (remote_order hy).2] at hit
    exact either.resolve_left (fun q => (lo x q).not_ge hit.1)
  rw [← (measured_width P d G p cut c side).2]
  exact ⟨(measure_mono first).trans ((measure_union_le ..).trans (add_le_add le_rfl A.small)),
    (measure_mono last).trans ((measure_union_le ..).trans (add_le_add le_rfl A.small))⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
