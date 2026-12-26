module

public import SquarePacking.WastedSpace.GridThreshold.Cells

/-! # Two estimates for the grid obstruction

`GridTestNearLine` controls the test mass near grid lines. The diagonal
estimate `GridCutoffFourierBound` bounds the angular energy retained by
the cutoff. Stating both here lets the obstruction argument use them
independently of the proofs of the two estimates.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace

/-- Near either grid line, a tile of sufficiently small inclination has
test mass at least one. -/
def GridTestNearLine : Prop :=
  ∃ (p : ℝ → ℝ) (η : ℝ), 0 < η ∧ Continuous p ∧ Function.Periodic p 1 ∧
    (∀ t, 0 ≤ p t) ∧ (∀ t, p t ≤ 1) ∧
    ∀ {ε : ℝ}, 0 < ε → ε < η → ∀ q : UnitSquare, q.inclination < η → nearGridLine q →
      1 ≤ ∫ z in q.closedTile, gridTest ε p z

/-- Section 6's diagonal-mode estimate before absorption. Only the coefficient
of `Y/(K ε)` must stay bounded independently of the cutoff constant `K`. -/
def GridCutoffFourierBound : Prop :=
  ∃ L K₁ : ℝ, 0 < L ∧ ∀ K ≥ K₁, ∃ F η : ℝ, 0 < F ∧ 0 < η ∧
    ∀ {k n : ℕ} {ε : ℝ}, k ^ 2 < n → 0 < ε → ε ≤ η →
    ∀ P : Packing (Fin n) (k + ε) (k + ε),
      let X := cutoffEnergy P (fun i => gridCutoff K ε (P.tile i))
      let E := P.waste
      let Y := AboveInt.nonSlitWaste P ε
      X ≤ L * Y / (K * ε) + F * (1 + E + ε * E ^ 2 + Real.sqrt ε * E * Y)

end SquarePacking.WastedSpace
