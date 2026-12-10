module

public import SquarePacking.CubePacking.SixFaceSoundness
public import SquarePacking.CubePacking.SixFaceHalfStripVerified
public import SquarePacking.CubePacking.SixFaceOnePlaneVerified
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # The six-face transfers from square packing to cube packing -/

@[expose] public section
noncomputable section

open Set Filter
open scoped ENNReal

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

theorem halfStrip_wall : WallEstimate (1 / 2) (17 / 20) (25 / 62) := by
  convert wall_of_cover halfStrip_covered using 1 <;> norm_num [Cut.depth, Cut.areaWeight]

theorem onePlane_wall : WallEstimate (17 / 20) (17 / 20) (13 / 28) := by
  convert wall_of_cover onePlane_covered using 1 <;> norm_num [Cut.depth, Cut.areaWeight]

end SixFace

/-- Exact finite transfer from the half-strip estimate. Division is natural-number floor. -/
theorem cStar_transfer_halfStrip {k : ℕ} (hk : 2 ≤ k) :
    (75 * SquarePacking.cStar k + 44) / 62 ≤ cStar k :=
  SixFace.halfStrip_transfer_of_wall SixFace.halfStrip_wall hk

/-- Exact affine transfer from the one-plane estimate, in integer arithmetic. -/
theorem cStar_transfer_onePlane {k : ℕ} (hk : 2 ≤ k) :
    19500 * (SquarePacking.cStar k + 1) < 14000 * (cStar k + 1) + 34391 :=
  SixFace.onePlane_transfer_of_wall SixFace.onePlane_wall hk

/-- Above a planar threshold of two the cubic threshold exceeds the planar one. -/
theorem cStar_strict_of_planar_two {k : ℕ} (hk : 2 ≤ k) (hp : 2 ≤ SquarePacking.cStar k) :
    SquarePacking.cStar k + 1 ≤ cStar k :=
  SixFace.strict_of_halfStrip SixFace.halfStrip_wall hk hp

/-- Every planar obstruction after at least two deletions transfers with one more deletion. -/
theorem minimumSide_cube_sub_succ_of_planar {k j : ℕ} (hk : 2 ≤ k) (hj : 2 ≤ j)
    (hjk : j ≤ k ^ 2) (hp : SquarePacking.minimumSide (k ^ 2 - j) = k) :
    minimumSide (k ^ 3 - (j + 1)) = k :=
  SixFace.minimumSide_of_halfStrip SixFace.halfStrip_wall hk hj hjk hp

/-- The planar three-deletion theorem at a given side gives four cubic deletions. -/
theorem minimumSide_cube_sub_four_of_planar {k : ℕ} (hk : 3 ≤ k)
    (hp : SquarePacking.minimumSide (k ^ 2 - 3) = k) : minimumSide (k ^ 3 - 4) = k :=
  minimumSide_cube_sub_succ_of_planar (by omega) (by decide : 2 ≤ 3)
    (hk.trans (Nat.le_pow (by decide : 0 < 2))) hp

/-- Every coefficient strictly below `39/28` eventually bounds the ratio from below. -/
theorem cStar_ratio_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, 39 / 28 - ε ≤ (cStar k : ℝ) / (SquarePacking.cStar k : ℝ) :=
  SixFace.ratio_of_onePlane SixFace.onePlane_wall hε

/-- The limit inferior is taken in the extended nonnegative reals so it also
covers the possibility of an unbounded ratio. -/
theorem cStar_ratio_liminf :
    ENNReal.ofReal (39 / 28) ≤
      liminf (fun k : ℕ => ENNReal.ofReal ((cStar k : ℝ) / (SquarePacking.cStar k : ℝ)))
        atTop := by
  apply (le_liminf_iff' (by isBoundedDefault) (by isBoundedDefault)).mpr
  intro y hy
  have finite : y ≠ ⊤ := (hy.trans_le (le_top : ENNReal.ofReal (39 / 28) ≤ ⊤)).ne
  have hreal := (ENNReal.toReal_lt_toReal finite ENNReal.ofReal_ne_top).mpr hy
  rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 39 / 28)] at hreal
  filter_upwards [cStar_ratio_eventually (sub_pos.mpr hreal)] with k hk
  rw [← ENNReal.ofReal_toReal finite]
  exact ENNReal.ofReal_le_ofReal (by linarith only [hk])

/-- Take the better of the two finite integer bounds at a given side length. -/
theorem cStar_transfer_max {k : ℕ} (hk : 2 ≤ k) :
    max ((75 * SquarePacking.cStar k + 44) / 62)
      ((19500 * (SquarePacking.cStar k + 1) - 34391) / 14000) ≤ cStar k := by
  refine max_le (cStar_transfer_halfStrip hk) ?_
  have h := cStar_transfer_onePlane hk
  omega

end SquarePacking.CubePacking
