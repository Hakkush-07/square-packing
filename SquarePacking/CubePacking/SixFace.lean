module

public import SquarePacking.CubePacking.SixFace.Soundness

/-! # The six-face transfers from square packing to cube packing

Each transfer assumes only the replay for its own cut. Witnesses and the
runner for these two finite checks are in `verification/external/six-face`.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.CubePacking

namespace SixFace

private theorem Covered.alternative {mode : Cut} {t : Dichotomy.Box} (cover : Covered mode t)
    (q : UnitCube) (pos : ∀ j, 0 ≤ q.verticalRow j) (sorted : Antitone q.verticalRow)
    (wall : ∀ p ∈ q.closedTile, 0 ≤ p 2) (hn : 0 < t.n)
    (inside : t.contains (q.verticalRow 1) (q.verticalRow 2)) : Alternative mode q := by
  induction cover with
  | leaf ok => exact BoxTest.accepts_sound hn q pos sorted wall inside ok
  | @split t _ _ _ _ ll lu ul uu =>
    obtain ⟨hb₁, hb₂, hc₁, hc₂⟩ := inside
    obtain ⟨i, il, iu⟩ := Dichotomy.Box.bisect hb₁ hb₂
    obtain ⟨j, jl, ju⟩ := Dichotomy.Box.bisect hc₁ hc₂
    have width : 0 < 2 * t.n := by omega
    cases i <;> cases j
    · exact ll width ⟨il, iu, jl, ju⟩
    · exact lu width ⟨il, iu, jl, ju⟩
    · exact ul width ⟨il, iu, jl, ju⟩
    · exact uu width ⟨il, iu, jl, ju⟩

private theorem wall_of_cover {mode : Cut} (cover : Covered mode Dichotomy.Box.root) :
    WallEstimate mode.depth (17 / 20) ((mode.depth : ℝ) - mode.areaWeight) := by
  apply wallEstimate_of_alternatives
  intro q pos sorted wall
  have hs := q.sum_sq_verticalRow
  rw [Fin.sum_univ_three] at hs
  have first : q.verticalRow 0 ≤ 1 := by
    nlinarith only [hs, sq_nonneg (q.verticalRow 1), sq_nonneg (q.verticalRow 2),
      sq_nonneg (q.verticalRow 0 - 1)]
  have upper (j : Fin 3) : q.verticalRow j ≤ 1 := (sorted (Fin.zero_le j)).trans first
  apply cover.alternative q pos sorted wall (by decide)
  simpa only [Dichotomy.Box.contains, Dichotomy.Box.root, Nat.cast_zero, Nat.cast_one,
    mul_one, zero_add] using And.intro (pos 1) ⟨upper 1, pos 2, upper 2⟩

theorem halfStrip_wall (h : Replay .halfStrip) : WallEstimate (1 / 2) (17 / 20) (25 / 62) := by
  convert wall_of_cover (halfStrip_covered h) using 1 <;> norm_num [Cut.depth, Cut.areaWeight]

theorem onePlane_wall (h : Replay .onePlane) : WallEstimate (17 / 20) (17 / 20) (13 / 28) := by
  convert wall_of_cover (onePlane_covered h) using 1 <;> norm_num [Cut.depth, Cut.areaWeight]

end SixFace

/-- Exact finite transfer from the half-strip estimate. Division is natural-number floor. -/
theorem cStar_transfer_halfStrip (h : SixFace.Replay .halfStrip) {k : ℕ} (hk : 2 ≤ k) :
    (75 * SquarePacking.cStar k + 44) / 62 ≤ cStar k :=
  SixFace.halfStrip_transfer_of_wall (SixFace.halfStrip_wall h) hk

/-- Exact affine transfer from the one-plane estimate, in integer arithmetic. -/
theorem cStar_transfer_onePlane (h : SixFace.Replay .onePlane) {k : ℕ} (hk : 2 ≤ k) :
    19500 * (SquarePacking.cStar k + 1) < 14000 * (cStar k + 1) + 34391 :=
  SixFace.onePlane_transfer_of_wall (SixFace.onePlane_wall h) hk

/-- Above a planar threshold of two the cubic threshold exceeds the planar one. -/
theorem cStar_strict_of_planar_two (h : SixFace.Replay .halfStrip) {k : ℕ}
    (hk : 2 ≤ k) (hp : 2 ≤ SquarePacking.cStar k) :
    SquarePacking.cStar k + 1 ≤ cStar k :=
  SixFace.strict_of_halfStrip (SixFace.halfStrip_wall h) hk hp

/-- Every planar obstruction after at least two deletions transfers with one more deletion. -/
theorem minimumSide_cube_sub_succ_of_planar (h : SixFace.Replay .halfStrip)
    {k j : ℕ} (hk : 2 ≤ k) (hj : 2 ≤ j) (hjk : j ≤ k ^ 2)
    (hp : SquarePacking.minimumSide (k ^ 2 - j) = k) :
    minimumSide (k ^ 3 - (j + 1)) = k :=
  SixFace.minimumSide_of_halfStrip (SixFace.halfStrip_wall h) hk hj hjk hp

/-- The planar three-deletion theorem at a given side gives four cubic deletions. -/
theorem minimumSide_cube_sub_four_of_planar (h : SixFace.Replay .halfStrip) {k : ℕ} (hk : 3 ≤ k)
    (hp : SquarePacking.minimumSide (k ^ 2 - 3) = k) : minimumSide (k ^ 3 - 4) = k :=
  minimumSide_cube_sub_succ_of_planar h (by omega) (by decide : 2 ≤ 3)
    (hk.trans (Nat.le_pow (by decide : 0 < 2))) hp

/-- Take the better of the two finite integer bounds at a given side length. -/
theorem cStar_transfer_max (half : SixFace.Replay .halfStrip) (plane : SixFace.Replay .onePlane)
    {k : ℕ} (hk : 2 ≤ k) :
    max ((75 * SquarePacking.cStar k + 44) / 62)
      ((19500 * (SquarePacking.cStar k + 1) - 34391) / 14000) ≤ cStar k := by
  refine max_le (cStar_transfer_halfStrip half hk) ?_
  have h := cStar_transfer_onePlane plane hk
  omega

/-- Transfer a planar endpoint using the full integer half-strip bound. -/
theorem le_cStar_of_planar (half : SixFace.Replay .halfStrip) {k j d : ℕ}
    (hk : 2 ≤ k) (hj : j ≤ k ^ 2) (planar : SquarePacking.minimumSide (k ^ 2 - j) = k)
    (bound : 62 * d ≤ 75 * j + 44) : d ≤ cStar k := by
  have hp : j ≤ SquarePacking.cStar k := Nat.le_findGreatest hj planar
  have hc := cStar_transfer_halfStrip half hk
  omega

/-- A lower bound on the cubic threshold gives the whole interval up to the grid. -/
theorem minimumSide_interval_of_le_cStar {k d n : ℕ} (hk : 0 < k) (hd : d ≤ cStar k)
    (lo : k ^ 3 - d ≤ n) (hi : n ≤ k ^ 3) : minimumSide n = k := by
  have h : k ^ 3 - n ≤ cStar k := by omega
  simpa only [Nat.sub_sub_self hi] using
    (le_cStar_iff (k := k) (c := k ^ 3 - n) hk (Nat.sub_le ..)).mp h

/-- Seven planar deletions give nine cubic deletions. -/
theorem nine_le_cStar_of_planar_seven (half : SixFace.Replay .halfStrip) {k : ℕ} (hk : 3 ≤ k)
    (planar : SquarePacking.minimumSide (k ^ 2 - 7) = k) : 9 ≤ cStar k :=
  le_cStar_of_planar half (by omega)
    ((by decide : 7 ≤ 3 ^ 2).trans (Nat.pow_le_pow_left hk 2)) planar (by decide)

/-- Eight planar deletions give ten cubic deletions. -/
theorem ten_le_cStar_of_planar_eight (half : SixFace.Replay .halfStrip) {k : ℕ} (hk : 3 ≤ k)
    (planar : SquarePacking.minimumSide (k ^ 2 - 8) = k) : 10 ≤ cStar k :=
  le_cStar_of_planar half (by omega)
    ((by decide : 8 ≤ 3 ^ 2).trans (Nat.pow_le_pow_left hk 2)) planar (by decide)

/-- Nine planar deletions give eleven cubic deletions. -/
theorem eleven_le_cStar_of_planar_nine (half : SixFace.Replay .halfStrip) {k : ℕ} (hk : 3 ≤ k)
    (planar : SquarePacking.minimumSide (k ^ 2 - 9) = k) : 11 ≤ cStar k :=
  le_cStar_of_planar half (by omega)
    ((by decide : 9 ≤ 3 ^ 2).trans (Nat.pow_le_pow_left hk 2)) planar (by decide)

/-- At a single side only the corresponding planar equality is needed. -/
theorem minimumSide_cube_sub_ten_of_planar (half : SixFace.Replay .halfStrip) {k : ℕ} (hk : 3 ≤ k)
    (planar : SquarePacking.minimumSide (k ^ 2 - 8) = k) : minimumSide (k ^ 3 - 10) = k := by
  have h10 : 10 ≤ k ^ 3 := (by decide : 10 ≤ 3 ^ 3).trans (Nat.pow_le_pow_left hk 3)
  exact (le_cStar_iff (by omega) h10).mp (ten_le_cStar_of_planar_eight half hk planar)

/-- A uniform multiplicative consequence of the half-strip bound.
For a planar threshold of six, the floor bound gives exactly seven. -/
theorem cStar_seven_sixths (half : SixFace.Replay .halfStrip) {k : ℕ} (hk : 2 ≤ k)
    (hp : 2 ≤ SquarePacking.cStar k) :
    7 * SquarePacking.cStar k ≤ 6 * cStar k := by
  by_cases small : SquarePacking.cStar k ≤ 6
  · have := cStar_strict_of_planar_two half hk hp
    omega
  · have := cStar_transfer_halfStrip half hk
    omega

/-- Keeping the additive one, every coefficient strictly below 7/6 works. -/
theorem cStar_transfer_offset (half : SixFace.Replay .halfStrip) {k : ℕ} (hk : 2 ≤ k)
    (hp : 2 ≤ SquarePacking.cStar k) {a : ℝ} (ha : 0 < a) (small : a < 7 / 6) :
    1 + ⌊a * SquarePacking.cStar k⌋₊ ≤ cStar k := by
  have bound : 7 * (SquarePacking.cStar k : ℝ) ≤ 6 * (cStar k : ℝ) := by
    exact_mod_cast cStar_seven_sixths half hk hp
  have pos : 0 < (SquarePacking.cStar k : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  rw [add_comm, ← Nat.lt_iff_add_one_le, Nat.floor_lt (by positivity)]
  linarith only [bound, mul_lt_mul_of_pos_right small pos]

end SquarePacking.CubePacking
