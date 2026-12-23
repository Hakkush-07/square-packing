module

public import SquarePacking.Finite.Goebel.Comparison
import Mathlib.Tactic.Linarith

/-! # Standard strips and their upright extensions

The finite packing inputs concern only fresh strips at integer parts
25 through 99. The comparison for every larger strip, the transfer to
extensions and the three count cutoffs are deductions in Lean.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel

open Real WastedSpace.CompressionAngles WastedSpace.NonintegerOptima

/-- Fractional part of the certified two-orientation side at integer part m. -/
def stripOffset (m : ℕ) : ℝ :=
  if 61 ≤ m then 13 / 20 else if 52 ≤ m then 2 / 3 else 702259 / 1000000

/-- The finite packing checks in verification/external/goebel/verify.py.
Only one orientation budget and one target side are needed at each m. -/
structure StripChecks : Prop where
  free : ∀ m : ℕ, 25 ≤ m → m < 33 →
    ∃ T < (m : ℝ) + √2 / 2, T ∈ feasibleSides (stripCount m)
  three : ∀ m : ℕ, 33 ≤ m → m < 37 →
    (m : ℝ) + 702259 / 1000000 ∈ sides 3 (stripCount m)
  two : ∀ m : ℕ, 37 ≤ m → m < 100 →
    (m : ℝ) + stripOffset m ∈ sides 2 (stripCount m)

/-- Discarding squares and increasing the orientation budget cannot increase the side. -/
theorem side_le_of_subcount {n N i j : ℕ} (hi : 1 ≤ i) (ij : i ≤ j) (le : n ≤ N) :
    side j n ≤ side i N := by
  obtain ⟨hl, P, S, size, cover⟩ := side_attained hi N
  exact side_le ⟨hl, ⟨fun k => P.tile (Fin.castLE le k), fun k => P.contained _,
    fun _ _ ne => P.disjoint ((Fin.castLE_injective le).ne ne)⟩, S, size.trans ij, fun _ => cover _⟩

/-- The quantitative comparisons also hold for every smaller tile count. -/
theorem StripChecks.bounds (checks : StripChecks) {m n : ℕ} (le : n ≤ stripCount m) :
    (33 ≤ m → side 3 n ≤ m + 702259 / 1000000) ∧
    (37 ≤ m → side 2 n ≤ m + 702259 / 1000000) ∧
    (52 ≤ m → side 2 n ≤ m + 2 / 3) ∧
    (61 ≤ m → side 2 n ≤ m + 13 / 20) := by
  have pair (hm : 37 ≤ m) : side 2 n ≤ m + stripOffset m := by
    apply (side_le_of_subcount (by decide : 1 ≤ 2) le_rfl le).trans
    rcases lt_or_ge m 100 with small | large
    · exact side_le (checks.two m hm small)
    · simpa [stripOffset, show 61 ≤ m by omega] using standard_large large
  have first (hm : 37 ≤ m) : side 2 n ≤ m + 702259 / 1000000 := by
    apply (pair hm).trans
    unfold stripOffset
    split_ifs <;> linarith
  refine ⟨?_, first, ?_, ?_⟩
  · intro hm
    rcases lt_or_ge m 37 with small | large
    · exact (side_le_of_subcount (by decide : 1 ≤ 3) le_rfl le).trans
        (side_le (checks.three m hm small))
    · exact (side_le_of_subcount (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) le_rfl).trans (first large)
  · intro hm
    apply (pair (by omega)).trans
    simp only [stripOffset, ite_eq_left hm]
    split <;> linarith
  · intro hm
    simpa [stripOffset, hm] using pair (by omega)

/-- At integer part m, the side is m + 1/√2. The bounds at 24, 32 and 36
force the three successive ranges of the finite packing inputs. -/
theorem StripChecks.improve (checks : StripChecks) {m n : ℕ} (hm : 2 ≤ m)
    (le : n ≤ stripCount m) :
    (586 < n → minimumSide n < m + √2 / 2) ∧
    (1037 < n → side 3 n < m + √2 / 2) ∧
    (1311 < n → side 2 n < m + √2 / 2) := by
  have past (j : ℕ) (large : stripCount j < n) : j < m := by
    by_contra! h
    exact large.not_ge (le.trans ((Nat.le_add_right _ _).trans (stripCount_extension hm h)))
  obtain ⟨a, b, c⟩ := stripCount_thresholds
  obtain ⟨three, two, -⟩ := checks.bounds le
  have better : (m : ℝ) + 702259 / 1000000 < m + √2 / 2 := by
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]
  refine ⟨?_, fun hn => (three (past 32 (b ▸ hn))).trans_lt better,
    fun hn => (two (past 36 (c ▸ hn))).trans_lt better⟩
  intro hn
  rcases lt_or_ge m 33 with small | large
  · obtain ⟨T, lt, fit⟩ := checks.free m (past 24 (a ▸ hn)) small
    exact ((minimumSide_mono le).trans (minimumSide_le_iff.mpr fit)).trans_lt lt
  · exact ((minimum_le (by decide : 1 ≤ 3) n).trans (three large)).trans_lt better

/-- The count of the standard strip starting at k and extended to m.
Taking m = k recovers the unextended case. -/
theorem StripChecks.extensions (checks : StripChecks) {k m : ℕ} (hk : 2 ≤ k) (km : k ≤ m) :
    let n := stripCount k + (m ^ 2 - k ^ 2)
    (586 < n → minimumSide n < m + √2 / 2) ∧
    (1037 < n → side 3 n < m + √2 / 2) ∧
    (1311 < n → side 2 n < m + √2 / 2) :=
  checks.improve (hk.trans km) (stripCount_extension hk km)

end SquarePacking.Goebel
