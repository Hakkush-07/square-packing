module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Slabs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Selecting the slabs of one moving window

Use a fixed margin of two on each side for the continuation.
The wall speed guarantees a common interval for nearby heights.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

open scoped NNReal

variable {ι : Type*} {v : Point → ℝ} {t₀ : ℝ}

def heights (F : TransverseFlow v t₀) (X Y : ι → ℝ) (a b l r ρ : ℝ) : Set ℝ :=
  {t | l ≤ t ∧ t + 1 ≤ r ∧
    ∃ i j σ, Seed X Y i j (F.position t a + 2) (F.position t b - 2) t ρ σ}

theorem packing_slabs :
    ∃ K > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → ∀ d : TransportDirection,
      let v := d.sectionVelocity (capVelocity tile δ)
      ∀ {t₀ a b l r : ℝ} (F : TransverseFlow v t₀), a ≤ b → t₀ ∈ Icc l r →
      (∀ t ∈ Icc l r, F.position t a + 12 ≤ F.position t b) →
      let A := 2 * anchorTilt tile δ d a b t₀ +
        K * Restart.swept F (windowDensity tile ∘ d.physical) a b l r
      ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 / 10 → A < ρ ^ 3 / 1024 → A / (ρ / 2) < δ →
      let X := transverse tile d 1
      let Y := level tile d
      ∃ S, Slabs (heights F X Y a b l r ρ) (rowError A ρ) S ∧
        ∀ t ∈ S, ∃ i j σ,
          let u := F.position t a + 2
          let z := F.position t b - 2
          Seed X Y i j u z t ρ σ ∧
            Persistence X Y (fun k => (tile k).inclination) i j u z t ρ σ (rowError A ρ) := by
  obtain ⟨K, hk, persist⟩ := packing_persistence
  refine ⟨K, hk, ?_⟩
  intro ι tile hd δ hp hs d v t₀ a b l r F ab anchor wide A ρ pr sr small cap X Y
  let T := heights F X Y a b l r ρ
  let θ := fun i => (tile i).inclination
  have runs (t : ℝ) (ht : t ∈ T) : ∃ i j σ,
      Seed X Y i j (F.position t a + 2) (F.position t b - 2) t ρ σ ∧
      Persistence X Y θ i j (F.position t a + 2) (F.position t b - 2) t ρ σ (rowError A ρ) := by
    obtain ⟨lt, tr, i, j, σ, seed⟩ := ht
    exact ⟨i, j, σ, seed, persist tile hd hp hs d F ab anchor pr sr small cap
      lt tr le_rfl le_rfl seed⟩
  have lower (t) (ht : t ∈ T) :
      LowerRow X Y θ (F.position t a + 2 + 2) (F.position t b - 2 - 2) t (rowError A ρ) := by
    obtain ⟨i, j, σ, seed, R⟩ := runs t ht
    exact R.lower seed.sign (fun _ => UnitSquare.inclination_nonneg _)
  have speed (p) : ‖v p‖ ≤ 1 := by
    have h := ((field_regular hd hp hs).2.2 (d.physical p)).2
    have n := h.trans (show 2 * δ ≤ 1 by linarith [Real.pi_le_four])
    cases d <;> simpa [v, TransportDirection.sectionVelocity, TransportDirection.physical] using n
  have bound : rowError A ρ ≤ 1 / 20 := by
    rw [rowError, div_le_iff₀ (pow_pos pr 2)]
    linarith only [small, mul_le_mul_of_nonneg_right sr (sq_nonneg ρ), pow_pos pr 2]
  have sub : T ⊆ Icc l r := fun _ ht => ⟨ht.1, by linarith [ht.2.1]⟩
  have cluster (t) (ht : t ∈ T) (s) (hs' : s ∈ T) (close : |t - s| < 1 / 3) :
      |t - s| ≤ 2 * rowError A ρ := by
    have shift (c) : |F.position t c - F.position s c| < 1 / 3 := by
      have lip := (F.lipschitz_trajectory (L := 1) (by simpa using speed) c).dist_le_mul t s
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at lip
      exact lip.trans_lt close
    have room := wide t (sub ht)
    exact shared_tile hd (lower t ht) (lower s hs')
      (x := F.position t a + 6) ⟨by linarith, by linarith⟩
      ⟨by linarith [abs_lt.mp (shift a)], by linarith [abs_lt.mp (shift b)]⟩ bound close
  obtain ⟨S, D⟩ := choose_slabs (isCompact_Icc.totallyBounded.subset sub) bound cluster
  exact ⟨S, D, fun t ht => runs t (D.seeds t ht)⟩

end SquarePacking.WastedSpace.SharpWaste.Charging
