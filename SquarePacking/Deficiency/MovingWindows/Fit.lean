module

public import SquarePacking.Deficiency.MovingWindows.Height
public import SquarePacking.Deficiency.MovingWindows.Select
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two ways to pay the frozen contact error

A long window uses the phase bound on the upper row. A short one uses
the weighted height differences there. Only the latter test sees the
moving reference, and it sees it only at the upper slab endpoint. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.MovingWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {ι : Type} {tile : ι → UnitSquare} {δ ρ η κ τ B t : ℝ}
  {Q : Tube tile δ} {R : Work}

/-- The finite short-window input to the contact estimate. -/
def HeightFit (Q : Tube tile δ) (ρ κ B t s : ℝ) : Prop :=
  ∃ H : ℝ,
    4 * (12 * Q.L * B + 32 * B ^ 2 + 2 * H) + 2 * endpointError B Q.L δ ≤
      κ * (ρ * Q.floor / 4) ∧
    ∀ {h p : ℝ} {i j : ℤ} {f g : ℤ → ι},
      PairRows tile Q.d (Q.F.position t Q.a) Q.D t B ρ h p i j f g →
      |Q.M * s - rise Q.w (Q.F.position t Q.a) h (level tile Q.d ∘ g) i j| ≤ H

/-- This alternative uses the old fixed reference, in particular zero
for the long profiles of the deficiency argument. -/
def PhaseFit (Q : Tube tile δ) (ρ κ B t s : ℝ) : Prop :=
  s = Q.slope ∧ ∃ q H, ‖q‖ = 1 ∧ Q.phaseCost (t + 1 / 2) q ≤ H ∧
    affordable B Q.L H Q.D Q.slope δ ρ κ Q.floor

def Fits (Q : Tube tile δ) (R : Work) (ρ κ B : ℝ) (s : ℝ → ℝ) : Prop :=
  ∀ t ∈ R.kept, HeightFit Q ρ κ B t (s (t + 1 / 8)) ∨ PhaseFit Q ρ κ B t (s (t + 1 / 8))

theorem kept_time (T : Selected Q R ρ η B) (ht : t ∈ R.kept) :
    t ∈ Icc (Q.l + 1) (Q.r - 2) := by
  have inside : t ∈ Icc R.first R.last := (included_mem ht).2 ⟨by linarith, by linarith⟩
  exact ⟨T.start.trans inside.1, inside.2.trans T.stop⟩

theorem fixed_fit {H : ℝ} (T : Selected Q R ρ η B)
    (phase : ∀ t ∈ Icc Q.l Q.r, ∃ q : ℂ, ‖q‖ = 1 ∧ Q.phaseCost t q ≤ H)
    (budget : affordable B Q.L H Q.D Q.slope δ ρ κ Q.floor) :
    Fits Q R ρ κ B (fun _ => Q.slope) := by
  intro t ht
  have h := kept_time T ht
  obtain ⟨q, unit, cost⟩ := phase (t + 1 / 2) ⟨by linarith [h.1], by linarith [h.2]⟩
  exact Or.inr ⟨rfl, q, H, unit, cost, budget⟩

open scoped NNReal in
theorem paid {h p : ℝ} {i j : ℤ} {f g : ℤ → ι} {s : ℝ → ℝ}
    (T : Selected Q R ρ η B) (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (C : Accuracy τ ρ η κ)
    (fit : Fits Q R ρ κ B s) (ht : t ∈ R.kept)
    (P : PairRows tile Q.d (Q.F.position t Q.a) Q.D t B ρ h p i j f g) :
    4 * (P.data C T.tiny hd T.weight).loss (Q.M * s (t + 1 / 8)) +
      2 * endpointError B Q.L δ ≤ κ * (ρ * Q.floor / 4) := by
  rcases fit t ht with ⟨H, budget, approx⟩ | ⟨eq, q, H, unit, phase, budget⟩
  · have le := height_loss P C T.tiny hd T.weight (s (t + 1 / 8))
    linarith only [budget, le, approx P]
  rw [eq]
  have time := kept_time T ht
  have room := T.room t ⟨by linarith [time.1], by linarith [time.2]⟩
  unfold Tube.width at room
  have speed (z) := (Q.speed hd hp hs z).trans (show 2 * δ ≤ 1 by linarith [Real.pi_le_four])
  have lip (x) : |Q.F.position (t + 1 / 2) x - Q.F.position t x| ≤ 1 := by
    have le := (Q.F.lipschitz_trajectory (L := 1) (by simpa using speed) x).dist_le_mul
      (t + 1 / 2) t
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at le
    exact le.trans (abs_le.mpr (by constructor <;> linarith))
  have next : t + 1 / 2 ∈ Icc Q.l Q.r := ⟨by linarith [time.1], by linarith [time.2]⟩
  have err := P.loss C T.tiny hd T.weight (by linarith [abs_le.mp (lip Q.a)])
    (by linarith [abs_le.mp (lip Q.b)]) (T.slow _ next) unit phase
  unfold affordable at budget
  linarith only [budget, err]

end SquarePacking.Deficiency.MovingWindows
