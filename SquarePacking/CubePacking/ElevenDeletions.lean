module

public import SquarePacking.CubePacking.SixFace

/-! # Eleven deletions from a cubic grid

The planar input is asa.jp's nine-deletion theorem from side 32.
The transfer needs only the half-strip replay and this cited theorem.
-/

@[expose] public section

namespace SquarePacking.CubePacking

variable (half : SixFace.Replay .halfStrip)
    (planar : ∀ k : ℕ, 32 ≤ k → SquarePacking.minimumSide (k ^ 2 - 9) = k)

include half planar

theorem eleven_le_cStar {k : ℕ} (hk : 32 ≤ k) : 11 ≤ cStar k :=
  eleven_le_cStar_of_planar_nine half (by omega) (planar k hk)

theorem minimumSide_eleven_deletions_interval {k n : ℕ} (hk : 32 ≤ k)
    (lo : k ^ 3 - 11 ≤ n) (hi : n ≤ k ^ 3) : minimumSide n = k :=
  minimumSide_interval_of_le_cStar (by omega) (eleven_le_cStar half planar hk) lo hi

theorem minimumSide_eleven_deletions {k : ℕ} (hk : 32 ≤ k) : minimumSide (k ^ 3 - 11) = k :=
  minimumSide_eleven_deletions_interval half planar hk le_rfl (Nat.sub_le ..)

theorem twelve_le_packingDeficiency {k : ℕ} (hk : 32 ≤ k) : 12 ≤ packingDeficiency k := by
  rw [packingDeficiency_eq_cStar_add_one (by omega)]
  exact Nat.succ_le_succ (eleven_le_cStar half planar hk)

end SquarePacking.CubePacking
