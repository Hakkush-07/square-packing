module

public import SquarePacking.CubePacking.Deficiency
public import SquarePacking.CubePacking.SquareSections.Counting
public import SquarePacking.CubePacking.SquareSections.LocalChecks
public import SquarePacking.CubePacking.SquareSections.Supports

/-! # Twenty squares from 114 cubes

The one-cube estimate is certified externally. The planar inputs at 21 and 20
squares occur only in the corollaries that use them.
-/

public section
noncomputable section

namespace SquarePacking.CubePacking.SquareSections

/-- If the budget for at most `m` squares is too small, a single sampled plane
contains more. Its qualifying sections give an inscribed planar packing. -/
theorem common_plane (cover : OneCubeBound) {n m : ℕ} {L : ℝ}
    (P : Packing (Fin n) L) (hL : 0 ≤ L) (hlt : L < 5)
    (budget : 410624 * 25 + 59600 * (m : ℝ) < 100000 * n) :
    ∃ z, m < (P.squareTiles z).card ∧ Regular P z := by
  obtain ⟨u, _, k, _, regular, _, bound⟩ := counting_plane cover P hL hlt
  refine ⟨u + height k, ?_, regular⟩
  by_contra! le
  have hc : ((P.squareTiles (u + height k)).card : ℝ) ≤ m := by exact_mod_cast le
  have hsq : L ^ 2 ≤ 5 ^ 2 := pow_le_pow_left₀ hL hlt.le 2
  simp only [Fintype.card_fin] at bound
  linarith

theorem twenty_on_one_plane (cover : OneCubeBound) {L : ℝ}
    (P : Packing (Fin 114) L) (hL : 0 ≤ L) (hlt : L < 5) :
    ∃ z, 20 ≤ (P.squareTiles z).card ∧ Regular P z :=
  common_plane cover (m := 19) P hL hlt (by norm_num)

private theorem comparison (cover : OneCubeBound) {n m : ℕ} (grid : m + 1 ≤ 25)
    (budget : 410624 * 25 + 59600 * (m : ℝ) < 100000 * n) :
    SquarePacking.minimumSide (m + 1) ≤ minimumSide n := by
  have five : SquarePacking.minimumSide (m + 1) ≤ 5 :=
    (SquarePacking.minimumSide_mono grid).trans_eq (SquarePacking.minimumSide_sq 5)
  by_contra! h
  obtain ⟨L, ⟨hL, ⟨P⟩⟩, hlt⟩ := minimumSide_lt_iff.mp h
  obtain ⟨z, hcount, regular⟩ := common_plane cover P hL (hlt.trans_le five) budget
  have count := (Nat.succ_le_of_lt hcount).trans (regular.card_le_planar hL)
  exact hlt.not_ge (SquarePacking.minimumSide_le_iff.mpr
    ⟨hL, (SquarePacking.nonempty_packing_iff hL hL).mpr count⟩)

/-- The three cube-to-square comparisons require only the single-cube certificate. -/
theorem planar_comparisons (cover : OneCubeBound) :
    SquarePacking.minimumSide 20 ≤ minimumSide 114 ∧
    SquarePacking.minimumSide 21 ≤ minimumSide 115 ∧
    SquarePacking.minimumSide 23 ≤ minimumSide 116 :=
  ⟨comparison cover (n := 114) (m := 19) (by decide) (by norm_num),
   comparison cover (n := 115) (m := 20) (by decide) (by norm_num),
   comparison cover (n := 116) (m := 22) (by decide) (by norm_num)⟩

private theorem interval {first n : ℕ} (atFirst : 5 ≤ minimumSide first)
    (lo : first ≤ n) (hi : n ≤ 125) : minimumSide n = 5 :=
  le_antisymm ((minimumSide_mono hi).trans_eq (minimumSide_cube 5))
    (atFirst.trans (minimumSide_mono lo))

/-- Planar area for 25 squares gives the interval from 117 without a planar record. -/
theorem side_five_from_117 (cover : OneCubeBound) {n : ℕ}
    (lo : 117 ≤ n) (hi : n ≤ 125) : minimumSide n = 5 :=
  interval ((SquarePacking.minimumSide_sq 5).ge.trans
    (comparison cover (n := 117) (m := 24) (by decide) (by norm_num))) lo hi

/-- Evan Daniel's planar result supplies this equality at 21 squares. -/
theorem side_five_from_115 (cover : OneCubeBound) (planar : SquarePacking.minimumSide 21 = 5)
    {n : ℕ} (lo : 115 ≤ n) (hi : n ≤ 125) : minimumSide n = 5 :=
  interval (planar.ge.trans (planar_comparisons cover).2.1) lo hi

/-- Joost de Winter's planar result supplies the equality at 20 squares (T-397). -/
theorem side_five_from_114 (cover : OneCubeBound) (planar : SquarePacking.minimumSide 20 = 5)
    {n : ℕ} (lo : 114 ≤ n) (hi : n ≤ 125) : minimumSide n = 5 :=
  interval (planar.ge.trans (planar_comparisons cover).1) lo hi

theorem ten_deletions (cover : OneCubeBound) (planar : SquarePacking.minimumSide 21 = 5) :
    10 ≤ cStar 5 :=
  (le_cStar_iff (by decide) (by decide)).mpr
    (side_five_from_115 cover planar (n := 115) (by decide) (by decide))

theorem eleven_deletions (cover : OneCubeBound) (planar : SquarePacking.minimumSide 20 = 5) :
    11 ≤ cStar 5 :=
  (le_cStar_iff (by decide) (by decide)).mpr
    (side_five_from_114 cover planar (n := 114) (by decide) (by decide))

private theorem quantitative (cover : OneCubeBound) {n m : ℕ}
    (planar : SquarePacking.minimumSide (m + 1) = 5)
    (small : (100000 * (n : ℝ) - 59600 * m) / 410624 ≤ 5 ^ 2) :
    √((100000 * (n : ℝ) - 59600 * m) / 410624) ≤ minimumSide n := by
  by_contra! h
  obtain ⟨L, ⟨hL, ⟨P⟩⟩, hlt⟩ := minimumSide_lt_iff.mp h
  have h5 := hlt.trans_le (Real.sqrt_le_iff.mpr ⟨by norm_num, small⟩)
  obtain ⟨u, _, k, _, regular, _, bound⟩ := counting_plane cover P hL h5
  have cap : SquarePacking.packingNumber L L ≤ m := by
    by_contra! hex
    have fits := (SquarePacking.nonempty_packing_iff (n := m + 1) hL hL).mpr hex
    exact h5.not_ge (planar ▸ SquarePacking.minimumSide_le_iff.mpr ⟨hL, fits⟩)
  have hc : ((P.squareTiles (u + height k)).card : ℝ) ≤ m := by
    exact_mod_cast (regular.card_le_planar hL).trans cap
  simp only [Fintype.card_fin] at bound
  exact hlt.not_ge (Real.sqrt_le_iff.mpr ⟨hL, by linarith⟩)

theorem lower_114 (cover : OneCubeBound) (planar : SquarePacking.minimumSide 21 = 5) :
    4.98595 < √((114 - 20 * 0.596) / 4.10624) ∧
    √((114 - 20 * 0.596) / 4.10624) ≤ minimumSide 114 := by
  constructor
  · apply (Real.lt_sqrt (by norm_num)).mpr
    norm_num
  · convert quantitative cover (n := 114) (m := 20) planar (by norm_num) using 1
    norm_num

theorem lower_113 (cover : OneCubeBound) (planar : SquarePacking.minimumSide 20 = 5) :
    4.97607 < √((113 - 19 * 0.596) / 4.10624) ∧
    √((113 - 19 * 0.596) / 4.10624) ≤ minimumSide 113 := by
  constructor
  · apply (Real.lt_sqrt (by norm_num)).mpr
    norm_num
  · convert quantitative cover (n := 113) (m := 19) planar (by norm_num) using 1
    norm_num

end SquarePacking.CubePacking.SquareSections
