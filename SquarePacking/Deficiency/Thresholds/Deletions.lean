module

public import SquarePacking.Deficiency.Thresholds.Basic
public import SquarePacking.Finite.SixDeletions
public import SquarePacking.Finite.SevenDeletions
public import SquarePacking.Finite.EightDeletions
public import SquarePacking.Finite.NineDeletions

/-! # Thresholds for six through ten deletions

Each deduction keeps the external results as hypotheses. A strict packing
rules out starting at its side, regardless of the deficiency at smaller sides.
-/

@[expose] public section

namespace SquarePacking.Deficiency.Thresholds

private theorem after_failure {k d : ℕ} (hk : 1 ≤ k)
    (fit : minimumSide (k ^ 2 - d) < k) : k < deletionThreshold d := by
  by_contra! h
  exact fit.ne (((le_iff_minimumSide hk).mp h).2 k le_rfl)

theorem six_eq_six (fit : minimumSide 19 < 5) (s30 : minimumSide 30 = 6)
    (s43 : minimumSide 43 = 7) (s58 : minimumSide 58 = 8)
    (uniform : Finite.SixDeletions.Uniform) (small : Finite.SixDeletions.FiniteChecks) :
    deletionThreshold 6 = 6 := by
  have lb := after_failure (d := 6) (k := 5) (by decide) (by simpa using fit)
  refine le_antisymm ((le_iff_minimumSide (by decide)).mpr ⟨by decide, ?_⟩) lb
  intro k hk
  by_cases large : 9 ≤ k
  · exact Finite.minimumSide_six_deletions uniform small large
  interval_cases k
  · simpa using s30
  · simpa using s43
  · simpa using s58

theorem seven_le_ten (s93 : minimumSide 93 = 10) (checks : Finite.SevenDeletions.ExactChecks)
    (middle : ∀ k : ℕ, 15 ≤ k → k ≤ 18 → minimumSide (k ^ 2 - 7) = k)
    (large : ∀ k : ℕ, 19 ≤ k → minimumSide (k ^ 2 - 7) = k) : deletionThreshold 7 ≤ 10 := by
  refine (le_iff_minimumSide (by decide)).mpr ⟨by decide, fun k hk => ?_⟩
  rcases hk.eq_or_lt with rfl | h
  · simpa using s93
  · exact Finite.minimumSide_seven_deletions_of_eleven checks middle large h

theorem eight_le_thirteen (checks : Finite.EightDeletions.ExactChecks)
    (cited : Finite.EightDeletions.Cited) : deletionThreshold 8 ≤ 13 :=
  (le_iff_minimumSide (by decide)).mpr
    ⟨by decide, fun _ hk => Finite.minimumSide_eight_deletions checks cited hk⟩

theorem nine_ge_ten (fit : minimumSide 72 < 9) : 10 ≤ deletionThreshold 9 :=
  after_failure (k := 9) (d := 9) (by decide) (by simpa using fit)

theorem nine_le_seventeen {F : ℕ → Finite.NineDeletions.Rows}
    (replay : Finite.NineDeletions.Replay F)
    (large : ∀ k : ℕ, 27 ≤ k → minimumSide (k ^ 2 - 9) = k) : deletionThreshold 9 ≤ 17 :=
  (le_iff_minimumSide (by decide)).mpr
    ⟨by decide, fun _ hk => Finite.minimumSide_nine_deletions replay large hk⟩

theorem ten_le_forty (s1590 : minimumSide 1590 = 40) (s1671 : minimumSide 1671 = 41)
    (large : ∀ k : ℕ, 42 ≤ k → minimumSide (k ^ 2 - 10) = k) : deletionThreshold 10 ≤ 40 := by
  refine (le_iff_minimumSide (by decide)).mpr ⟨by decide, fun k hk => ?_⟩
  by_cases h : 42 ≤ k
  · exact large k h
  interval_cases k
  · simpa using s1590
  · simpa using s1671

end SquarePacking.Deficiency.Thresholds
