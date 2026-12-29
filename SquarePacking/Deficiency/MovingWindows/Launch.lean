module

public import SquarePacking.Deficiency.MovingWindows.Fit
public import SquarePacking.WastedSpace.SharpWaste.Charging.Tolerance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The fixed slope on long windows

The existing phase transport estimate applies with incoming slope
zero. One tolerance suffices for all long windows, including those
with zero swept waste. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.MovingWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}

def LongInput (Q : Tube tile δ) (K J A ρ ξ D h : ℝ) : Prop :=
  Q.slope = 0 ∧ ∃ q β, Q.Scaled q K J A ρ ξ D h β

theorem long_fit :
    ∃ A > (0 : ℝ), ∀ {K J τ ρ η κ ξ D : ℝ}, 0 < K → Accuracy τ ρ η κ →
      0 < κ → 0 < ξ → 0 < D →
    ∃ h > (0 : ℝ), ∀ {ι : Type} {tile : ι → UnitSquare} {δ : ℝ},
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      0 < δ → δ ≤ slopeCutoffAngle → ∀ Q : Tube tile δ, LongInput Q K J A ρ ξ D h →
      Small Q ρ η K J ∧ ∀ R, Selected Q R ρ η (rowError (Q.tilt K) ρ) →
        Fits Q R ρ κ (rowError (Q.tilt K) ρ) (fun _ => 0) := by
  obtain ⟨C, A, hc, ha, phase⟩ := packing_window
  refine ⟨A, ha, ?_⟩
  intro K J τ ρ η κ ξ D hk acc pk px pd
  obtain ⟨h, ph, small⟩ := Tube.tolerance (J := J) hk hc ha acc pk px pd
  refine ⟨h, ph, ?_⟩
  rintro ι tile δ hd hp hs Q ⟨zero, q, β, scaled⟩
  have T := small hp scaled
  refine ⟨⟨T.toBasic, T.localBudget, T.smallCap, T.tiny, T.capped, T.nearby, T.flat⟩, ?_⟩
  intro R sel
  have room (t) (ht : t ∈ Icc Q.l Q.r) : Q.F.position t Q.a + 3 ≤ Q.F.position t Q.b := by
    have w := T.room t ht
    unfold Tube.width at w
    linarith [T.wide]
  have fit : ∀ t ∈ Icc Q.l Q.r, ∃ q' : ℂ, ‖q'‖ = 1 ∧
      Q.phaseCost t q' ≤ Q.phaseBound C A q := by
    intro t ht
    obtain ⟨q', unit, cost⟩ := phase tile hd hp hs Q.d Q.F T.order T.time T.anchor room
      T.phase t ht T.unit Q.slope
    refine ⟨q', unit, ?_⟩
    unfold Tube.phaseBound Tube.phaseCost
    rw [Q.F.initial, Q.F.initial]
    exact cost
  simpa only [zero] using fixed_fit sel fit T.price

end SquarePacking.Deficiency.MovingWindows
