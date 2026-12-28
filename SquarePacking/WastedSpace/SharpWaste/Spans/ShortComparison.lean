module

public import SquarePacking.WastedSpace.SharpWaste.Spans.ComparisonArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two sides of the comparison on a scheduled family

The excess is bounded everywhere on the active strips. The deficit
estimate uses an eligible trace and the change of slope along that
life. Only the latter estimate pays the floor.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging Restart

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z}

def comparisonSlack (G N α U ξ e : ℝ) :=
  (2 * α + 2 * slopeLoss G N α U + 4 * ξ) * e

theorem short_floor {i : ↥f.chosen} {z : Point}
    (hit : touches f.flow i.val z)
    (t : ShortTube f.flow i.val.piece.left i.val.piece.right i.val.piece.born i.val.stop
      z.2 (reading P.pinwheelCompletion δ d z) K J A ρ ξ D h γ (e * U) k e (f.short i))
    (sg : γ ≤ 1 / 10) (pu : 0 < U) (pe : 0 < e) (nf : 0 ≤ ξ) :
    (f.short i).floor / (f.short i).M ≤ 4 * ξ * e := by
  obtain ⟨_,a⟩ := t.scaled
  have live := f.schedule.data.active _ (f.sub i.property)
  have width := (f.schedule.fit.width live hit.1).1
  have mass := t.mass
  rw [t.left,t.right] at mass
  have size : U ≤ 4 * (f.short i).M := by nlinarith
  rw [a.floorSize,div_le_iff₀ a.weight.pos]
  linarith only [mul_le_mul_of_nonneg_left size (show 0 ≤ ξ * e by positivity)]

def ComparisonBounds (f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z)
    (R : ↥f.chosen → Work) (C G : ℝ) :=
  (∑ i, areaError (f.short i) (R i) C) ≤
    (6 * U + 3) * C * ((diskArea 200).toReal * P.waste) ∧
  ∀ i, ∀ z : Point, z.2 ∈ Icc (R i).first (R i).last → z.1 ∈ closedStrip (f.short i) z.2 →
    let g := magnitude P.pinwheelCompletion δ d z
    let v := (f.short i).value (R i) z.2
    let err := profileError (f.short i) (R i) C z.2
    v ≤ g + err ∧
    (TraceFit P d δ (3 * U) α e z → g ≤ k * e →
      g ≤ v + err + comparisonSlack G N α U ξ e)

theorem short_comparison :
    ∃ C G T : ℝ, 0 < C ∧ 0 < G ∧ 0 < T ∧
    ∀ {n : ℕ} {L δ : ℝ} (P : Packing (Fin n) L L),
    0 ≤ L → 0 < δ → δ ≤ slopeCutoffAngle →
    ∀ {d : TransportDirection} {s r W M e α β U N k K J A ρ ξ D h γ Z η κ : ℝ}
      (f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z),
    6 ≤ U → 0 < e → 0 < N → 0 ≤ k → 0 < α → 0 ≤ ξ → γ ≤ 1 / 10 →
    3 * U * (k * e) ≤ 1 / 2 → tiltLimit T N k α U e ≤ δ / 2 →
    2 * Real.pi * (3 * U) * (tiltLimit T N k α U e + k * e) ≤ 1 →
    ∀ {X : Set Point}, Anchored f (eligible P d M e α δ k X)
        (reading P.pinwheelCompletion δ d) →
      (∀ z, eligible P d M e α δ k X z → TraceFit P d δ (3 * U) α e z) →
    ∀ R : ↥f.chosen → Work, (∀ i, ∃ B H, (f.short i).Ready (R i) ρ η κ B H) →
      ComparisonBounds f R C G := by
  obtain ⟨C,pc,grad⟩ := directional_gradients
  obtain ⟨G,T,pg,pt,slope⟩ := life_slope
  refine ⟨C,G,T,pc,pg,pt,?_⟩
  intro n L δ P hl hp hs d s r W M e α β U N k K J A ρ ξ D h γ Z η κ f
    big pe pn nk pa nf sg slow cap scale X anchors fits R ready
  have pu : 0 < U := by linarith
  have hs' : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  have hd := P.pinwheelCompletion_disjoint hl hl
  have field := grad _ hd hp hs'
  refine ⟨short_area hl hp hs' pu sg pc.le field ready,?_⟩
  intro i z time inside g v err
  obtain ⟨x,ok,hit,t⟩ := anchors.anchor i
  obtain ⟨_,_,data⟩ := ready i
  have tz := extends_time data time
  have eq : (f.short i).transform =
      compareAt (2 * k * e) (f.short i).slope ((f.short i).floor / (f.short i).M) := by
    rw [t.slope,t.transform]
  have top := comparison_above data.toBasic hd hp (field _) (R i) eq (z := z) tz inside
  rw [t.axis] at top
  refine ⟨top,?_⟩
  intro trace low
  have here : touches f.flow i.val z := by
    rw [t.start,t.stop] at tz
    rw [closedStrip,(t.walls z.2).1,(t.walls z.2).2] at inside
    exact ⟨tz,inside⟩
  have life := f.schedule.data.active _ (f.sub i.property)
  have a := slope P hl hp hs f.schedule.fit big pe pn nk pa slow cap scale life
    (by linarith [f.duration i]) hit here (fits _ ok) trace ok.2.2.2.2 low
  have thin : magnitude P.pinwheelCompletion δ (f.short i).d z ≤ 2 * k * e := by
    rw [t.axis]
    exact low.trans (by linarith [mul_nonneg nk pe.le])
  have lo := comparison_below data.toBasic hd hp (field _) (R i) eq tz inside thin
    (a := 2 * α * e) (b := slopeLoss G N α U * e)
    (by rw [t.axis]; exact trace_magnitude trace) (by rw [t.slope,t.axis]; exact a)
  rw [t.axis] at lo
  exact lo.trans (add_le_add le_rfl (by
    unfold comparisonSlack
    linarith only [short_floor hit t sg pu pe nf]))

end SquarePacking.WastedSpace.SharpWaste.Spans
