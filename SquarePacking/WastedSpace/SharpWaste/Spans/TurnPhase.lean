module

public import SquarePacking.WastedSpace.SharpWaste.Spans.TurnField
public import SquarePacking.WastedSpace.SharpWaste.Eligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The vertical phase after a clockwise turn

Time is reversed. The phase becomes a constant times the conjugate,
including at points where the phase has its background value.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

namespace Quarter

open scoped ComplexConjugate

def reversePhase (L : ℝ) (z : ℂ) := gridPhase L * conj z

theorem reverse_grid (L x : ℝ) : reversePhase L (gridPhase x) = gridPhase (L - x) := by
  have h : conj (gridPhase x) = gridPhase (-x) := by
    simp only [gridPhase,Circle.coe_exp,← Complex.exp_conj,Complex.ofReal_mul,
      Complex.ofReal_neg,map_mul,Complex.conj_ofReal,Complex.conj_I]
    congr 1
    ring
  rw [reversePhase,h,← gridPhase_add,sub_eq_add_neg]

theorem reverse_twice (L : ℝ) (z : ℂ) : reversePhase L (reversePhase L z) = z := by
  have h : gridPhase L * conj (gridPhase L) = 1 := by
    change reversePhase L (gridPhase L) = 1
    rw [reverse_grid,sub_self,gridPhase_zero]
  simp only [reversePhase,map_mul,starRingEnd_self_apply,← mul_assoc,h,one_mul]

theorem reverse_dist (L : ℝ) (z w : ℂ) :
    ‖reversePhase L z - reversePhase L w‖ = ‖z - w‖ := by
  rw [reversePhase,reversePhase,← mul_sub,← map_sub,norm_mul,norm_gridPhase,one_mul,
    RCLike.norm_conj]

variable {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L)

theorem turned_phase (hl : 0 ≤ L) (p : Point) :
    verticalCharacter (packing P).pinwheelCompletion (boardTurn L p) =
      reversePhase L (horizontalCharacter P.pinwheelCompletion p) := by
  let Q := packing P
  let f := UnitSquare.canonical ∘ Q.pinwheelCompletion
  let g := fun i => (P.pinwheelCompletion i).canonical.swapAxes
  have mf (i) : boardTurn L p ∈ (f (perm _ i)).openTile ↔
      p ∈ (P.pinwheelCompletion i).openTile := by
    simp only [f,Q,Function.comp_apply,completion,UnitSquare.openTile_canonical,contains_open]
  have mg (i) : p.swap ∈ (g i).openTile ↔ p ∈ (P.pinwheelCompletion i).openTile := by
    simp [g]
  change axialPhase f _ = reversePhase L (axialPhase g _)
  by_cases h : ∃ i, p ∈ (P.pinwheelCompletion i).openTile
  · obtain ⟨i,hi⟩ := h
    rw [axialPhase_interior (tile := f)
        (sections_disjoint (Q.pinwheelCompletion_disjoint hl hl) .vertical)
      ((mf i).mpr hi),axialPhase_interior (tile := g)
        (sections_disjoint (P.pinwheelCompletion_disjoint hl hl) .horizontal) ((mg i).mpr hi)]
    have eq : f (perm _ i) = tile L (P.pinwheelCompletion i).canonical := by
      simp only [f,Q,Function.comp_apply,completion]
      rfl
    change gridPhase ((f (perm _ i)).verticalLift (boardTurn L p)) =
      reversePhase L (gridPhase ((g i).verticalLift p.swap))
    rw [reverse_grid,eq,UnitSquare.verticalLift,coord,UnitSquare.verticalLift,
      show g i = (P.pinwheelCompletion i).canonical.swapAxes from rfl,
      UnitSquare.coord_swapAxes,Prod.swap_swap]
    rw [show (boardTurn L p).2 = L - p.1 from rfl,Prod.snd_swap,Prod.snd_swap]
    rw [show L - p.1 - (-((P.pinwheelCompletion i).canonical.coord p).1 + 1 / 2) =
      L - (p.1 - (((P.pinwheelCompletion i).canonical.coord p).1 + 1 / 2)) - 1 by ring,
      gridPhase_sub_one]
  have a (i) : tileForward (f i) (boardTurn L p) = 0 := by
    obtain ⟨j,rfl⟩ := (perm (Fin n)).surjective i
    exact indicator_of_notMem (mt (mf j).mp (not_exists.mp h j)) _
  have b (i) : tileForward (g i) p.swap = 0 :=
    indicator_of_notMem (mt (mg i).mp (not_exists.mp h i)) _
  simp only [axialPhase,a,b,tsum_zero,sub_zero,reverse_grid]
  rfl

end Quarter

end SquarePacking.WastedSpace.SharpWaste.Spans
