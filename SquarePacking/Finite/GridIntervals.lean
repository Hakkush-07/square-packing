module

public import SquarePacking.Finite.FiveUnits
public import SquarePacking.Finite.Grid
public import SquarePacking.Finite.SixDeletions
import Mathlib.Tactic.Linarith

/-! # Two endpoints for the grid

A grid wastes five units at x² = k² + 5. If every packing with extra
tiles wastes strictly more than five, even the first extra tile is
excluded through x² = k² + 6, including the endpoint.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Finite.GridIntervals

/-- The part of de Winter's T-454 and its predecessors needed after the
four rows covered by the original grid certificates. -/
def Earlier : Prop :=
  ∀ k m : ℕ, 10 ≤ k → k ≤ 20 → 1 ≤ m → k ^ 2 + m + 7 ≤ (k + 1) ^ 2 →
    (k : ℝ) ^ 2 + m + 49 / 8 ≤ minimumSide (k ^ 2 + m) ^ 2

/-- Below side 21, the original table, the 49/8 correction and the last
six counts in each row suffice. No asymptotic estimates are needed. -/
theorem five_lt (grid : GridCertificates) (cited : CitedBounds) (earlier : Earlier)
    (walls : SixDeletions.Uniform) (boards : SixDeletions.FiniteChecks)
    {k n : ℕ} {x : ℝ} (hk : 6 ≤ k) (hk' : k ≤ 20) (lo : k ≤ x) (hi : x < k + 1)
    (more : k ^ 2 < n) (fit : minimumSide n ≤ x) : 5 < x ^ 2 - n := by
  have hx : 0 ≤ x := (Nat.cast_nonneg k).trans lo
  rcases lt_or_ge k 10 with small | ten
  · have last : (k : ℝ) + 1 ≤ 10 := by exact_mod_cast (show k + 1 ≤ 10 by omega)
    have floor : ⌊x⌋₊ = k := (Nat.floor_eq_iff hx).mpr ⟨lo, hi⟩
    exact five_lt_of_beats_grid grid cited ((show 6 ≤ (k : ℝ) by exact_mod_cast hk).trans lo)
      (hi.trans_le last) (by rwa [floor]) fit
  by_cases last : n + 7 ≤ (k + 1) ^ 2
  · have eq := Nat.add_sub_of_le more.le
    have test := earlier k (n - k ^ 2) ten hk' (by omega) (by rwa [eq])
    rw [eq, Nat.cast_sub more.le, Nat.cast_pow] at test
    linarith only [test, pow_le_pow_left₀ (minimumSide_attained n).1 fit 2]
  · have cap := minimumSide_six_deletions walls boards (k := k + 1) (by omega)
    have bound := minimumSide_mono (show (k + 1) ^ 2 - 6 ≤ n by omega)
    rw [cap, Nat.cast_add, Nat.cast_one] at bound
    exact (hi.not_ge (bound.trans fit)).elim

/-- The one-unit difference follows just from integrality of the count. -/
theorem optimal {k : ℕ} {x : ℝ} (lo : k ≤ x)
    (onlyGrid : minimumWaste x ≤ 5 → packingNumber x x = k ^ 2)
    (side : x ≤ Real.sqrt ((k : ℝ) ^ 2 + 6)) : packingNumber x x = k ^ 2 := by
  have hx : 0 ≤ x := (Nat.cast_nonneg k).trans lo
  have grid : k ^ 2 ≤ packingNumber x x := by
    simpa [pow_two] using packingNumber_mono hx hx lo lo
  by_contra ne
  have more : (k : ℝ) ^ 2 + 1 ≤ packingNumber x x := by
    exact_mod_cast (show k ^ 2 + 1 ≤ packingNumber x x by omega)
  apply ne
  apply onlyGrid
  unfold minimumWaste
  linarith only [more, (Real.le_sqrt hx (by positivity)).mp side]

theorem small (grid : GridCertificates) (cited : CitedBounds) (earlier : Earlier)
    (walls : SixDeletions.Uniform) (boards : SixDeletions.FiniteChecks)
    {k : ℕ} {x : ℝ} (hk : 6 ≤ k) (hk' : k ≤ 20) (lo : k ≤ x) (hi : x < k + 1) :
    (minimumWaste x ≤ 5 ↔ x ≤ Real.sqrt ((k : ℝ) ^ 2 + 5)) ∧
    (x ≤ Real.sqrt ((k : ℝ) ^ 2 + 6) → packingNumber x x = k ^ 2) := by
  have hx : 0 ≤ x := (Nat.cast_nonneg k).trans lo
  have lower : k ^ 2 ≤ packingNumber x x := by
    simpa [pow_two] using packingNumber_mono hx hx lo lo
  have cap (low : minimumWaste x ≤ 5) : packingNumber x x = k ^ 2 := by
    by_contra ne
    have fit := minimumSide_le_iff.mpr ⟨hx, packingNumber_attained x x⟩
    have waste := five_lt grid cited earlier walls boards hk hk' lo hi
      (lt_of_le_of_ne lower (Ne.symm ne)) fit
    exact waste.not_ge (by simpa only [minimumWaste, sq] using low)
  refine ⟨?_, optimal lo cap⟩
  rw [Real.le_sqrt hx (by positivity)]
  constructor
  · intro low
    rw [minimumWaste, cap low, Nat.cast_pow] at low
    linarith
  · intro side
    unfold minimumWaste
    linarith only [side, show (k : ℝ) ^ 2 ≤ packingNumber x x by exact_mod_cast lower]

theorem large {k : ℕ} {x : ℝ} (hk : 610 ≤ k) (lo : k ≤ x) (hi : x < k + 1)
    (geom : ∀ m : ℕ, 1 ≤ m → FiveUnits.Reduction k m) (checks : FiveUnits.UniformChecks) :
    (minimumWaste x ≤ 5 ↔ x ≤ Real.sqrt ((k : ℝ) ^ 2 + 5)) ∧
    (x ≤ Real.sqrt ((k : ℝ) ^ 2 + 6) → packingNumber x x = k ^ 2) := by
  obtain ⟨iff, cap⟩ := FiveUnits.grid_threshold hk lo hi geom checks
  exact ⟨iff, optimal lo cap⟩

end SquarePacking.Finite.GridIntervals
