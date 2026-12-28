module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Quarter
public import SquarePacking.WastedSpace.SharpWaste.VectorField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Smoothing commutes with turning the entire pinwheel

The signed and complex caps use angles modulo a quarter turn. Both
therefore commute with a rotation, including at the angle branch cut.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

namespace Quarter

variable {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L)

theorem rotated_field (g : UnitSquare → ℝ) (inv : ∀ q, g (tile L q) = g q) (p : Point) :
    tileField (packing P).pinwheelCompletion (g ∘ (packing P).pinwheelCompletion)
      (boardTurn L p) = tileField P.pinwheelCompletion (g ∘ P.pinwheelCompletion) p := by
  unfold tileField
  rw [← (perm (Fin n)).tsum_eq]
  apply tsum_congr
  intro i
  simp only [Function.comp_apply,completion,inv]
  by_cases h : p ∈ (P.pinwheelCompletion i).openTile
  · rw [indicator_of_mem (contains_open.mpr h),indicator_of_mem h]
  rw [indicator_of_notMem (mt contains_open.mp h),indicator_of_notMem h]

theorem smooth (g : UnitSquare → ℝ) (inv : ∀ q, g (tile L q) = g q) (p : Point) :
    smoothComponent (packing P).pinwheelCompletion g (boardTurn L p) =
      smoothComponent P.pinwheelCompletion g p := by
  unfold smoothComponent convolution
  rw [← (boardTurn_volume L).integral_comp (boardTurn L).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with z
  have sub : boardTurn L p - boardTurn L z = boardTurn 0 (p - z) := by
    ext <;> simp [boardTurn]
  rw [rotated_field P g inv,sub,angleKernel_turn]

theorem cap (δ : ℝ) (p : Point) :
    capField (packing P).pinwheelCompletion δ (boardTurn L p) =
      capField P.pinwheelCompletion δ p :=
  congrArg₂ Complex.mk (smooth P (signedCap δ) (fun _ => rfl) p)
    (smooth P (crossCap δ) (fun _ => rfl) p)

theorem signed (δ : ℝ) (p : Point) :
    signedField (packing P).pinwheelCompletion δ (boardTurn L p) =
      signedField P.pinwheelCompletion δ p :=
  smooth P (signedCap δ) (fun _ => rfl) p

end Quarter

end SquarePacking.WastedSpace.SharpWaste.Spans
