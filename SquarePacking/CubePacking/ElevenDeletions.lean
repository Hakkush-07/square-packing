module

public import SquarePacking.CubePacking.SixFace
public import SquarePacking.Finite.NineDeletions

/-! # Eleven deletions from a cubic grid

The half-strip transfer uses the same planar inputs as the square theorem,
with the finite replays at sides 17–26 and the cited result from side 27.
-/

@[expose] public section

namespace SquarePacking.CubePacking

variable (half : SixFace.Replay .halfStrip)
    {F : ℕ → Finite.NineDeletions.Rows} (replay : Finite.NineDeletions.Replay F)
    (large : ∀ k : ℕ, 27 ≤ k → SquarePacking.minimumSide (k ^ 2 - 9) = k)

include half replay large

theorem eleven_le_cStar {k : ℕ} (hk : 17 ≤ k) : 11 ≤ cStar k :=
  eleven_le_cStar_of_planar_nine half (by omega)
    (Finite.minimumSide_nine_deletions replay large hk)

theorem minimumSide_eleven_deletions_interval {k n : ℕ} (hk : 17 ≤ k)
    (lo : k ^ 3 - 11 ≤ n) (hi : n ≤ k ^ 3) : minimumSide n = k :=
  minimumSide_interval_of_le_cStar (by omega) (eleven_le_cStar half replay large hk) lo hi

theorem minimumSide_eleven_deletions {k : ℕ} (hk : 17 ≤ k) : minimumSide (k ^ 3 - 11) = k :=
  minimumSide_eleven_deletions_interval half replay large hk le_rfl (Nat.sub_le ..)

theorem twelve_le_packingDeficiency {k : ℕ} (hk : 17 ≤ k) : 12 ≤ packingDeficiency k := by
  rw [packingDeficiency_eq_cStar_add_one (by omega)]
  exact Nat.succ_le_succ (eleven_le_cStar half replay large hk)

end SquarePacking.CubePacking
