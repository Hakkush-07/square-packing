module

public import SquarePacking.Deficiency.Thresholds.Propagation
public import SquarePacking.Finite.SixDeletions
public import SquarePacking.StripMeasure

/-! # Small deletion counts and certified increments for K

The four strict packings are checked by verification/external/steps.
The sharpness example uses the six-deletion theorem and the cited value
for six tiles. Neither is needed for the increment bounds.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Deficiency.Thresholds

open Steps Finite.SixDeletions

theorem one : deletionThreshold 1 = 2 := by
  apply le_antisymm _ (two_le le_rfl)
  exact (le_iff_minimumSide (by decide)).mpr
    ⟨by decide, fun _ hk => StripMeasure.minimumSide_sq_sub_one hk⟩

theorem six_le_nine (uniform : Uniform) (small : FiniteChecks) :
    deletionThreshold 6 ≤ 9 :=
  (le_iff (by decide)).mpr fun _ hk => Finite.six_le_cStar uniform small hk

/-- Three copies of a last failure for two deletions would force
K(6) ≥ 3 K(2) − 4. This leaves just sides two and three to check. -/
theorem two (ct : CornerTest) (six : minimumSide 6 = 3)
    (uniform : Uniform) (small : FiniteChecks) : deletionThreshold 2 = 2 := by
  have a := superadditive ct (d := 2) (e := 2) (by decide) (by decide)
  have b := superadditive ct (d := 4) (e := 2) (by decide) (by decide)
  have c := six_le_nine uniform small
  norm_num at a b
  have le : deletionThreshold 2 ≤ 4 := by omega
  apply le_antisymm _ (two_le (by decide))
  apply (le_iff (by decide)).mpr
  intro n hn
  rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | h
  · have eq := packingDeficiency_eq_cStar_add_one (k := 2) (by decide)
    rw [Steps.two ct] at eq
    omega
  · have eq := (minimumSide_iff (d := 3) (k := 3) (by decide)).mp (by simpa using six)
    omega
  · exact (spec 2).2 n (le.trans h)

/-- No smaller universal loss is possible in the superadditivity inequality. -/
theorem sharp (ct : CornerTest) (six : minimumSide 6 = 3)
    (uniform : Uniform) (small : FiniteChecks) {loss : ℕ}
    (bound : ∀ d e : ℕ, 1 ≤ d → 1 ≤ e →
      deletionThreshold d + deletionThreshold e ≤ deletionThreshold (d + e) + loss) :
    2 ≤ loss := by
  have h := bound 1 1 le_rfl le_rfl
  rw [one, show 1 + 1 = (2 : ℕ) by rfl, two ct six uniform small] at h
  omega

variable (ct : CornerTest) {d : ℕ}
include ct

theorem twelve (fit : 157 ≤ strictPackingNumber 13) (hd : 1 ≤ d) :
    deletionThreshold d + 12 ≤ deletionThreshold (d + 12) :=
  increment ct hd (by decide) (by norm_num [packingDeficiency]; omega)

theorem sixteen (fit : 308 ≤ strictPackingNumber 18) (hd : 1 ≤ d) :
    deletionThreshold d + 17 ≤ deletionThreshold (d + 16) :=
  increment ct hd (by decide) (by norm_num [packingDeficiency]; omega)

theorem eighteen (fit : 423 ≤ strictPackingNumber 21) (hd : 1 ≤ d) :
    deletionThreshold d + 20 ≤ deletionThreshold (d + 18) :=
  increment ct hd (by decide) (by norm_num [packingDeficiency]; omega)

theorem nineteen (fit : 510 ≤ strictPackingNumber 23) (hd : 1 ≤ d) :
    deletionThreshold d + 22 ≤ deletionThreshold (d + 19) :=
  increment ct hd (by decide) (by norm_num [packingDeficiency]; omega)

theorem nineteen_mul (fit : 510 ≤ strictPackingNumber 23) {j : ℕ} (hj : 1 ≤ j) :
    22 * j + 2 ≤ deletionThreshold (19 * j) :=
  multiples ct (by decide) (by norm_num [packingDeficiency]; omega) hj

/-- Compare whole blocks of 18 and 19. The side-13 certificate supplies
the initial range before either block is available. -/
theorem block_bound (bt : ChainTest) (fit13 : 157 ≤ strictPackingNumber 13)
    (fit21 : 423 ≤ strictPackingNumber 21) (fit23 : 510 ≤ strictPackingNumber 23)
    (hd : 12 ≤ d) :
    d + 1 + max (2 * (d / 18)) (3 * (d / 19)) ≤ deletionThreshold d := by
  have base := blocks ct bt (by decide) hd (b := 0) (by norm_num [packingDeficiency]; omega)
  have a : d + 1 + 2 * (d / 18) ≤ deletionThreshold d := by
    by_cases h : 18 ≤ d
    · exact blocks ct bt (by decide) h (by norm_num [packingDeficiency]; omega)
    · omega
  by_cases h : 19 ≤ d
  · have b := blocks ct bt (by decide) h (b := 3) (by norm_num [packingDeficiency]; omega)
    omega
  · omega

/-- A single equality on a larger board can rule out a smaller strict packing. -/
theorem backward (bt : ChainTest) {k r : ℕ} (hk : 1 ≤ k)
    (h : minimumSide ((k + r) ^ 2 - (d + r + 1)) = ↑(k + r)) :
    minimumSide (k ^ 2 - d) = k := by
  have pos : 1 ≤ k + r := by omega
  have larger := (minimumSide_iff pos).mp h
  have bound := extend ct bt hk r
  rw [packingDeficiency_eq_cStar_add_one pos, packingDeficiency_eq_cStar_add_one hk] at bound
  exact (minimumSide_iff hk).mpr (by omega)

theorem fifty_eight (bt : ChainTest)
    (h : minimumSide 73 = 9 ∨ minimumSide 91 = 10 ∨ minimumSide 111 = 11) :
    minimumSide 58 = 8 := by
  rcases h with h | h | h
  · simpa using backward ct bt (k := 8) (d := 6) (r := 1) (by decide) (by norm_num; exact h)
  · simpa using backward ct bt (k := 8) (d := 6) (r := 2) (by decide) (by norm_num; exact h)
  · simpa using backward ct bt (k := 8) (d := 6) (r := 3) (by decide) (by norm_num; exact h)

theorem of_nine (bt : ChainTest) (h : deletionThreshold 9 ≤ 9) :
    deletionThreshold 7 ≤ 8 ∧ deletionThreshold 6 ≤ 7 := by
  have a := add ct bt (d := 7) (h := 2) (by decide) (by decide)
  have b := add ct bt (d := 6) (h := 3) (by decide) (by decide)
  norm_num at a b
  omega

end SquarePacking.Deficiency.Thresholds
