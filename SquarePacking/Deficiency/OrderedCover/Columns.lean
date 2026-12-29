module

public import SquarePacking.Deficiency.OrderedCover.Rows
public import SquarePacking.WastedSpace.SharpWaste.Spans.TurnPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The cut on a physical column

A clockwise quarter turn keeps the order along a column. Reflect the
argument of the test as well as the transverse coordinate. This restores
the original phase, including on gaps and tile boundaries. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.OrderedCover

open Filter

open StripCover Ordered WastedSpace.SharpWaste WastedSpace.SharpWaste.Spans

variable {n k : ℕ} (P : Packing (Fin n) k k)

def columnLift (x y : ℝ) := k - rowLift (Quarter.packing P) (k - x) y

theorem columnLift_measurable (x : ℝ) : Measurable (columnLift P x) :=
  measurable_const.sub (rowLift_measurable _ _)

theorem columnLift_phase (x y : ℝ) :
    gridPhase (columnLift P x y) = horizontalCharacter P.pinwheelCompletion (x, y) := by
  rw [columnLift, ← Quarter.reverse_grid, rowLift_phase]
  change Quarter.reversePhase k (verticalCharacter (Quarter.packing P).pinwheelCompletion
    (boardTurn k (x, y))) = _
  rw [Quarter.turned_phase P (Nat.cast_nonneg _), Quarter.reverse_twice]

def columnTest (δ ν x : ℝ) (f : ℝ → ℝ) (l u : ℕ) :=
  ∫ y in (l : ℝ)..u, lowTilt P δ ν y x * f (columnLift P x y)

theorem columnTest_eq (δ ν x : ℝ) (f : ℝ → ℝ) (l u : ℕ) :
    columnTest P δ ν x f l u =
      rowTest (Quarter.packing P) δ ν (k - x) (fun z => f (k - z)) l u := by
  unfold columnTest rowTest
  congr 1
  funext y
  have eq := Quarter.cap P δ (x, y)
  change capField _ _ (y, (k : ℝ) - x) = _ at eq
  rw [lowTilt, lowTilt, eq, columnLift]

private theorem reflect_test {f : ℝ → ℝ} {B K : ℝ} (t : Test f B K) (a : ℝ) :
    Test (fun z => f (a - z)) B K := by
  refine ⟨fun z => ?_, fun z => t.nonneg _, fun z => t.bounded _, fun x y => ?_⟩
  · rw [← sub_sub, t.periodic.sub_eq]
  have h := t.slope (a - x) (a - y)
  rw [show a - x - (a - y) = y - x by ring, abs_sub_comm y x] at h
  exact h

private theorem reflect_mean {f : ℝ → ℝ} {B K : ℝ} (t : Test f B K) (a : ℝ) :
    (∫ z in (0 : ℝ)..1, f (a - z)) = ∫ z in (0 : ℝ)..1, f z := by
  rw [intervalIntegral.integral_comp_sub_left, sub_zero]
  have h := t.periodic.intervalIntegral_add_eq (a - 1) 0
  rwa [zero_add, sub_add_cancel] at h

theorem columns {ε : ℝ} {cost : ℝ → ℝ → ℝ}
    (h : Covers (rowTest (Quarter.packing P)) k ε cost) :
    Covers (columnTest P) k ε cost := by
  obtain ⟨U, mu, size, rows⟩ := h
  have flip : MeasurePreserving (fun x : ℝ => (k : ℝ) - x) volume volume :=
    volume.measurePreserving_sub_left (k : ℝ)
  refine ⟨_ ⁻¹' U, mu.preimage flip.measurable,
    (flip.measure_preimage mu.nullMeasurableSet).trans_le size, ?_⟩
  intro x hx out
  obtain ⟨j, hj, split⟩ := rows (k - x)
    ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩ out
  refine ⟨j, hj, ?_⟩
  intro δ ν pd sd pv sv f B K t
  have le := split pd sd pv sv (reflect_test t k)
  rw [reflect_mean t] at le
  rw [columnTest_eq, columnTest_eq]
  exact le

/-- Fitting inside a square of side a supplies both strict width hypotheses. -/
theorem compressions {a : ℝ} (pa : 0 < a) (ak : a < k)
    (inside : ∀ i, (P.tile i).closedTile ⊆ rect a a) :
    P.StrictlyCompressed ∧ (Quarter.packing P).StrictlyCompressed := by
  refine ⟨⟨a, pa, ak, ?_⟩, ⟨a, pa, ak, ?_⟩⟩
  · intro i x hx
    exact ⟨(inside i hx).1, (P.contained i hx).2⟩
  intro i x hx
  refine ⟨?_, ((Quarter.packing P).contained i hx).2⟩
  obtain ⟨z, rfl⟩ := (boardTurn k).surjective x
  exact (inside i (Quarter.contains_closed.mp hx)).2

end SquarePacking.Deficiency.OrderedCover
