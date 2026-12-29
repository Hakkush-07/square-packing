module

public import SquarePacking.Deficiency.WallPhase.Sampling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Interior and exterior endpoints for a local comparison

An interior endpoint has a signed limiting slope away from zero on
the chosen interval. Exterior endpoints always have zero slope. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPhase

open WastedSpace.SharpWaste

open Spans

variable {ι : Type} {tile : ι → UnitSquare} {n : ℕ}
    {L δ d K α η x p : ℝ} {dir : TransportDirection} {A J : Set ℝ}

/-- The local alternatives after removing zeros at the limiting height.
Only the interior alternative uses the exceptional heights. -/
def Endpoint (tile : ι → UnitSquare) (dir : TransportDirection)
    (δ d L K α η x p : ℝ) (J A : Set ℝ) :=
  ((x = -5 ∨ x = L + 5) ∧ p = 0) ∨
  (Column tile dir δ d L K α x J A ∧ 3 * α + η ≤ |p| ∧ |p| + η ≤ K + 1 ∧
    ∀ z ∈ J, |traceLine tile δ (across dir) x z / d - p| ≤ η)

theorem Endpoint.time (data : Endpoint tile dir δ d L K α η x p J A) (hl : 0 ≤ L) :
    x ∈ Icc (-5) (L + 5) := by
  rcases data with ⟨h | h, _⟩ | ⟨c, _⟩
  · exact ⟨h.ge, by linarith⟩
  · exact ⟨by linarith, h.le⟩
  exact ⟨by linarith [c.board.1], by linarith [c.board.2]⟩

theorem Endpoint.fit {P : Packing (Fin n) L L}
    (data : Endpoint P.pinwheelCompletion dir δ d L K α η x p J A)
    (hl : 0 ≤ L) {z : ℝ} (hz : z ∈ J) (outside : z ∉ A)
    (room : rowSpan z (1 / d) ⊆ Icc 0 L) :
    Fit (phaseSection P.pinwheelCompletion dir x) (orient (across dir) p) d z
      ((1 + 12 * Real.pi) * α + 4 * Real.pi * η) := by
  rcases data with ⟨h, rfl⟩ | ⟨col, low, high, near⟩
  · rw [show orient (across dir) 0 = 0 by cases dir <;> simp [orient, across]]
    exact exterior hl dir h room _
  exact col.model z hz outside _ _ low high (near z hz)

theorem Endpoint.bound {P : Packing (Fin n) L L}
    (data : Endpoint P.pinwheelCompletion dir δ d L K α η x p J A)
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (nk : 0 ≤ K * d) (z : ℝ) :
    magnitude P.pinwheelCompletion δ (across dir) (x,z) ≤ K * d := by
  rcases data with ⟨out, _⟩ | ⟨col, _⟩
  · rw [cross_magnitude, magnitude, Prod.swap_prod_mk,
      cap_outside (P := P) hl hp hs dir (by
      rcases out with h | h
      · exact .inl (by linarith)
      · exact .inr (by linarith)), norm_zero]
    exact nk
  exact col.bound z

end SquarePacking.Deficiency.WallPhase
