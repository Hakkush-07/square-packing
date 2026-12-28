module

public import SquarePacking.WastedSpace.SharpWaste.Spans.TurnPhase
public import SquarePacking.WastedSpace.SharpWaste.Anchor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transfer flatness and the short affine fit through the turn
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

namespace Quarter

open scoped ComplexConjugate

variable {n : ℕ} {L M α e δ a b U k : ℝ} {P : Packing (Fin n) L L}

theorem box_turn (L : ℝ) (p : Point) (r : ℝ) :
    boardTurn L ⁻¹' box (boardTurn L p) r = box p r := by
  ext q
  rw [mem_preimage,mem_box_iff,mem_box_iff]
  change |q.2 - p.2| ≤ r ∧ |L - q.1 - (L - p.1)| ≤ r ↔ _
  rw [show L - q.1 - (L - p.1) = -(q.1 - p.1) by ring,abs_neg,and_comm]

theorem flat (hl : 0 ≤ L) {p : Point}
    (h : phaseFlat P.pinwheelCompletion .horizontal M e α p) :
    phaseFlat (packing P).pinwheelCompletion .vertical M e α (boardTurn L p) := by
  obtain ⟨c,h⟩ := h
  refine ⟨reversePhase L c,?_⟩
  rw [← (boardTurn_volume L).setIntegral_preimage_emb (boardTurn L).measurableEmbedding,
    box_turn]
  have eq (z : Point) :
      ‖character (packing P).pinwheelCompletion .vertical (boardTurn L z) - reversePhase L c‖ =
        ‖character P.pinwheelCompletion .horizontal z - c‖ := by
    change ‖verticalCharacter _ (boardTurn L z) - _‖ = ‖horizontalCharacter _ _ - _‖
    rw [turned_phase P hl,reverse_dist]
  simp_rw [eq]
  exact h

theorem reverse_error (L : ℝ) (z c : ℂ) (s x : ℝ) :
    ‖reversePhase L z - sectionPhase (reversePhase L c) (-s) x‖ =
      ‖z - sectionPhase c s x‖ := by
  have h : conj (gridPhase (x*s)) = gridPhase (x * -s) := by
    simpa [reversePhase] using reverse_grid 0 (x*s)
  rw [← reverse_dist L z (sectionPhase c s x)]
  simp only [sectionPhase,reversePhase,map_mul,h,mul_assoc]

theorem trace (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) {p : Point}
    (atx : p.2 ∈ Icc a b) (len : b - a ≤ 3 * U)
    (fit : ShortFit (packing P).pinwheelCompletion δ (3 * U) α e (boardTurn L p))
    (hi : ‖capField P.pinwheelCompletion δ p‖ ≤ k * e) :
    let slope := -signedField P.pinwheelCompletion δ p
    |slope| ≤ k * e ∧ anchorTilt P.pinwheelCompletion δ .horizontal a b p.1 ≤
      (b - a) * ((k + α) * e) ∧
    ∃ c : ℂ, ‖c‖ = 1 ∧
      (∫ y in Icc a b, sectionError (phaseSection P.pinwheelCompletion .horizontal p.1)
        c slope y) ≤ (1 + 12 * Real.pi) * α * e * (3 * U) ^ 2 := by
  rw [← cap P δ p] at hi
  obtain ⟨m,tilt,_,c,hc,err⟩ :=
    fit.anchor ((packing P).pinwheelCompletion_disjoint hl hl) hp hs atx len hi
  rw [signed] at m err
  refine ⟨by simpa only [abs_neg] using m,?_,reversePhase L c,?_,?_⟩
  · have eq (y : ℝ) : capField (packing P).pinwheelCompletion δ
        (TransportDirection.vertical.physical (y,(boardTurn L p).2)) =
        capField P.pinwheelCompletion δ
          (TransportDirection.horizontal.physical (y,p.1)) := cap P δ (p.1,y)
    unfold anchorTilt at *
    simp_rw [eq] at tilt
    exact tilt
  · simp only [reversePhase,norm_mul,norm_gridPhase,RCLike.norm_conj,hc,one_mul]
  apply le_trans _ err
  apply le_of_eq
  apply setIntegral_congr_fun measurableSet_Icc
  intro y _
  have eq : phaseSection P.pinwheelCompletion .horizontal p.1 y =
      reversePhase L (rowCharacter (packing P).pinwheelCompletion (boardTurn L p).2 y) := by
    change horizontalCharacter P.pinwheelCompletion (p.1,y) =
      reversePhase L (verticalCharacter _ (boardTurn L (p.1,y)))
    rw [turned_phase P hl,reverse_twice]
  dsimp only [sectionError]
  rw [eq,reverse_error]

end Quarter

end SquarePacking.WastedSpace.SharpWaste.Spans
