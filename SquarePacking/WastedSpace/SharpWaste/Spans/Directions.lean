module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Select a family in either direction on the board

A good point witnesses every life that contains it and lasts long
enough to leave room for the two adjusted ends.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

def eligible {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L)
    (d : TransportDirection) (M e α δ k : ℝ) (X : Set Point) (x : Point) :=
  x ∈ Icc 0 L ×ˢ Icc 0 L ∧ x ∉ X ∧ transverseFlat P d M e α x ∧
    ‖capField P.pinwheelCompletion δ (d.physical x)‖ ∈ Icc (3 * α * e) (k * e)

theorem direction_family :
    ∃ C > (0 : ℝ), ∀ {M α : ℝ}, 10 ≤ M → 0 < α → α ≤ 1 / 4 →
    ∃ B > (0 : ℝ), ∀ (d : TransportDirection) {n : ℕ} {L δ : ℝ}
    (P : Packing (Fin n) L L),
    0 ≤ L → 0 < δ → δ ≤ Real.pi / 8 →
    ∀ {s r W β U N e γ K J A ρ ξ D h k Z : ℝ}, 0 < U → 0 < N → 0 < e → 0 ≤ k →
    0 < γ → γ ≤ 1 / 10 → 0 ≤ ξ → launchPrice K J A ρ γ ≤ D →
    ShortPrice K J A ρ D (3 * (k + 1)) N → 3 * k ≤ D →
    0 < h → δ ≤ h → e * U ≤ h * δ → 10 ≤ γ * (U / 2) → 3 ≤ h * (γ * (U / 2)) →
    e ≤ γ / 2 → C * N * e ≤ γ / 2 → (1 + γ) * (3 * U) * (k * e) ≤ 1 / 8 →
    36 * (1 + 12 * Real.pi) * α ≤ h → 3 * U ≤ 1 / e → 3 * U + W + β ≤ M / e →
    (k + α) * e ≤ δ / 2 → (k + α) ^ 2 * e ≤ α →
    s ≤ -(10 * M / e) → L + 10 * M / e ≤ r →
    ∀ {I : Finset ℤ} {Q : ↥I → Tube P.pinwheelCompletion δ}
      {F : TransverseFlow (d.sectionVelocity
        (capVelocity P.pinwheelCompletion δ)) s},
      LongGrid F r W M e α β K J A ρ ξ D h γ I Q → Covers Q s r L Z →
      ∃ X : Set Point, MeasurableSet X ∧ volume X ≤ ENNReal.ofReal
        (B * P.waste / (3 * U * e ^ 3)) ∧
        ∃ f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z,
          f.flow = F ∧ Anchored f (eligible P d M e α δ k X)
            (reading P.pinwheelCompletion δ d) ∧
          ∀ z, eligible P d M e α δ k X z → TraceFit P d δ (3 * U) α e z := by
  obtain ⟨C,hc,make⟩ := board_schedule
  obtain ⟨C',hc',piece⟩ := launched_piece
  refine ⟨max C C',hc.trans_le (le_max_left ..),?_⟩
  intro M α hm pa sa
  obtain ⟨B,pb,separate⟩ := grid_separation hm pa sa
  refine ⟨B,pb,?_⟩
  intro d n L δ P hl hp hs s r W β U N e γ K J A ρ ξ D h k Z pu pn pe nk pg sg nf dp price
    scale ph cap rel wide slow small cost speed accuracy su fit cut sq start stop I Q F grid cover
  have both (a : ℝ) (le : a ≤ max C C') : a * N * e ≤ γ / 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le pn.le) pe.le).trans cost
  have pm : 0 < M := by linarith
  have st : s ≤ r := by linarith [show 0 < 10 * M / e by positivity]
  obtain ⟨Y,S,life⟩ := make P hl hp hs pu pe pn
    ((both C (le_max_left ..)).trans (by linarith)) st F
  obtain ⟨X,m,b,good⟩ := separate (d := d) P hl pe (by linarith) hp hs pu su
  have launch (z : Life) (hz : z ∈ S) (dur : z.piece.born + 5 ≤ z.stop)
      (x : Point) (ok : eligible P d M e α δ k X x) (hit : touches F z x) :
      ∃ T, ShortTube F z.piece.left z.piece.right z.piece.born z.stop x.2
        (reading P.pinwheelCompletion δ d x) K J A ρ ξ D h γ (e * U) k e T ∧
        (-3 * U ≤ T.a ∧ T.b ≤ L + 3 * U) ∧ ∀ j, Disjoint T.region (Q j).region := by
    obtain ⟨board,out,flat,band⟩ := ok
    obtain ⟨anchor,away⟩ := good x board out flat cut sq band
    have alive := life.data.active _ hz
    obtain ⟨T,t⟩ := piece P hl hp hs F life.fit pe nk pg sg nf dp price scale ph cap rel wide
      slow small (both C' (le_max_right ..)) speed (by linarith) accuracy alive
      (by linarith only [dur]) x hit.1 hit.2 anchor band.2
    have room : Icc (x.2 - 10 * M / e) (x.2 + 10 * M / e) ⊆ Icc s r :=
      Icc_subset_Icc (by linarith [board.2.1]) (by linarith [board.2.2])
    obtain ⟨l,r,dis⟩ := away grid life.fit fit room alive hit.1 hit.2 t
    exact ⟨T,t,⟨l,r⟩,dis⟩
  obtain ⟨f,eq,_,_,anchored⟩ := choose_family life grid cover
    (eligible P d M e α δ k X) (reading P.pinwheelCompletion δ d) launch
  refine ⟨X,m,b,f,eq,anchored,?_⟩
  rintro z ⟨board,out,flat,band⟩
  exact (good z board out flat cut sq band).1

end SquarePacking.WastedSpace.SharpWaste.Spans
