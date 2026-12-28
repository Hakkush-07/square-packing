module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Persistence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Persistence on an actual material window

A seed can be followed to both boundaries of the inner
interval. The estimates depend on the tilt at the anchor and
the swept waste of this window alone.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

theorem packing_persistence :
    ∃ K > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → ∀ d : TransportDirection,
      let v := d.sectionVelocity (capVelocity tile δ)
      ∀ {t₀ a b l r : ℝ} (F : TransverseFlow v t₀), a ≤ b → t₀ ∈ Icc l r →
      let A := 2 * anchorTilt tile δ d a b t₀ +
        K * Restart.swept F (windowDensity tile ∘ d.physical) a b l r
      ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 / 10 → A < ρ ^ 3 / 1024 → A / (ρ / 2) < δ →
      ∀ {t u z σ : ℝ} {i j : ι}, l ≤ t → t + 1 ≤ r →
      F.position t a + 2 ≤ u → z ≤ F.position t b - 2 →
      let X := transverse tile d 1
      let Y := level tile d
      Seed X Y i j u z t ρ σ →
      Persistence X Y (fun k => (tile k).inclination) i j u z t ρ σ (rowError A ρ) := by
  obtain ⟨K, hk, paid⟩ := paid_section
  refine ⟨K, hk, ?_⟩
  intro ι tile hd δ hp hs d v t₀ a b l r F ab anchor A ρ pr sr small cap
    t u z σ i j lt tr left right X Y seed
  have cost {s u z : ℝ} := paid tile hd hp hs d F ab anchor lt tr pr sr small cap
    (s := s) (u := u) (z := z)
  obtain ⟨H, plus⟩ := cost (u := u) (z := z) (abs_one : |(1 : ℝ)| = 1)
    (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  obtain ⟨G, minus⟩ := cost (u := -z) (z := -u) (show |(-1 : ℝ)| = 1 by simp)
    (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  apply seed.persist (G := G) plus
  rw [show (fun k => -X k) = transverse tile d (-1) by funext k; simp [X, transverse]]
  exact minus

end SquarePacking.WastedSpace.SharpWaste.Charging
