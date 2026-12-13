module

public import SquarePacking.Finite.FineGrid.Windows

/-! # The additional side length from the fine field's mass margin -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.Finite

/-- The fine field on the square must satisfy both the local coverage
checks and the directional estimates for the *same* density. -/
def WallEnvelope : Prop :=
  ∀ k : ℕ, 16 ≤ k → ∃ D : Density,
    LocalField fineProfile (k + 1 / 2) (k + 1 / 2) D ∧ WallGains (k + 1 / 2) D

theorem WallGains.packing_bound {L d : ℝ} {D : Density} (h : WallGains L D)
    (hc : D.Covers L L) (hL : 16 ≤ L) (hd₀ : 0 ≤ d) (hd : d ≤ 1 / 1000)
    {n : ℕ} (P : Packing (Fin n) (L + d) (L + d)) :
    (n : ℝ) ≤ D.total + (envelopeBound * (d / 2)) * (4 * (1025 / 1000 * L)) := by
  let v : Point := (-(d / 2), -(d / 2))
  let r := fun i => (P.tile i).translate v
  have hr : Pairwise fun i j => Disjoint (r i).openTile (r j).openTile := by
    intro i j hij
    rw [disjoint_left]
    intro p hp hp'
    exact disjoint_left.mp (P.disjoint hij)
      (((P.tile i).mem_openTile_translate v p).mp hp)
      (((P.tile j).mem_openTile_translate v p).mp hp')
  calc
    _ = ∑ _ : Fin n, (1 : ℝ) := by simp
    _ ≤ ∑ i, (D.mass (r i) + (envelopeBound * (d / 2)) *
        wallCount (L + d) (P.tile i).center) :=
      Finset.sum_le_sum fun i _ => h.cost hc hL hd₀ hd (P.contained i)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      apply add_le_add (D.sum_le_total_of_disjoint r hr)
      exact mul_le_mul_of_nonneg_left (wallCount_sum hL hd₀ hd P)
        (by unfold envelopeBound; positivity)

private theorem gain_of_density {k : ℕ} (hk : 16 ≤ k) {D : Density}
    (hf : LocalField fineProfile (k + 1 / 2) (k + 1 / 2) D) (hg : WallGains (k + 1 / 2) D) :
    (k : ℝ) + 1 / 2 + 1 / (84 * (k + 1 / 2 : ℝ)) < minimumSide (k ^ 2 + k - 5) := by
  let L := (k : ℝ) + 1 / 2
  let d := 1 / (84 * L)
  have hL : 16 ≤ L := by unfold L; linarith [show (16 : ℝ) ≤ k by exact_mod_cast hk]
  have hpos : 0 < 84 * L := by linarith
  have hd₀ : 0 ≤ d := by unfold d; positivity
  have hd : d ≤ 1 / 1000 := (div_le_iff₀ hpos).mpr (by linarith)
  have hgain : envelopeBound * (d / 2) * (4 * (1025 / 1000 * L)) < 1 / 2 := by
    have he : d * (84 * L) = 1 := div_mul_cancel₀ 1 hpos.ne'
    unfold envelopeBound
    linarith
  by_contra! h
  obtain ⟨_, ⟨P⟩⟩ := minimumSide_le_iff.mp h
  have hb := hg.packing_bound (hf.covers (fine_gap hk) (fine_gap hk)) hL hd₀ hd P
  rw [hf.total, budget_fine, Nat.cast_sub (by omega : 5 ≤ k ^ 2 + k)] at hb
  push_cast at hb
  unfold L at hgain
  linarith

theorem minimumSide_half_integer_gain (field : WallEnvelope) {k : ℕ} (hk : 16 ≤ k) :
    (k : ℝ) + 1 / 2 + 1 / (84 * (k + 1 / 2 : ℝ)) < minimumSide (k ^ 2 + k - 5) := by
  obtain ⟨_, hf, hg⟩ := field k hk
  exact gain_of_density hk hf hg

/-- The enlarged-square bound for the tabulated fine density needs the local
field certificate only at the chosen side. The wall-shift estimate is proved in Lean. -/
theorem minimumSide_half_integer_gain_of_fineGrid {k : ℕ} (hk : 16 ≤ k)
    (field : let L : ℝ := k + 1 / 2
      LocalField fineProfile L L (FineGrid.density L L)) :
    (k : ℝ) + 1 / 2 + 1 / (84 * (k + 1 / 2 : ℝ)) < minimumSide (k ^ 2 + k - 5) :=
  gain_of_density hk field (FineGrid.wallGains hk)

/-- Local field certificates for the tabulated measures give the family used by the
general packing theorem. The default gain proof is `FineGrid.wallGains`. -/
theorem wallEnvelope_of_fineGrid
    (field : ∀ k : ℕ, 16 ≤ k → let L : ℝ := k + 1 / 2
      LocalField fineProfile L L (FineGrid.density L L))
    (gains : ∀ k : ℕ, 16 ≤ k → let L : ℝ := k + 1 / 2
      WallGains L (FineGrid.density L L) := fun _ hk => FineGrid.wallGains hk) : WallEnvelope :=
  fun k hk => ⟨_, field k hk, gains k hk⟩

end SquarePacking.Finite
