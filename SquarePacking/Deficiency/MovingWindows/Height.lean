module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Trims
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From weighted height differences to the contact estimate

The height sum in W10 uses the centers of consecutive upper tiles.
Replacing a center by the actual face costs one weight increment
times the total inclination. Evaluating away from the center costs
a position error times the sum of the absolute slopes. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.MovingWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

/-- Nominal lower-row abscissas and actual upper-row heights. -/
def rise (w : ℝ → ℝ) (a h : ℝ) (Y : ℤ → ℝ) (i j : ℤ) :=
  ∑ k ∈ Finset.Icc i j, w (h + k - a) * (Y k - Y (k - 1))

private def faceOffset (q : UnitSquare) :=
  face q (-(1 / 2)) q.center.1 - q.center.2 - (-(1 / 2))

private theorem faceOffset_bound {q : UnitSquare} (sm : |q.angle| ≤ 1 / 640) :
    |faceOffset q| ≤ 2 * |q.angle| :=
  face_error (η := 1 / 10) le_rfl (by linarith) (by norm_num) (by norm_num)

private theorem identity {η p q : ℝ} (R : Interface ℤ η p q) (one : p + q = 1) :
    R.drift + R.sum (fun T => T.right.center.2 - T.left.center.2) =
      R.sum (fun T => faceOffset T.left - faceOffset T.right) +
        R.sum (Interface.correction p q 0) := by
  have eq := R.drift_identity one 0 0 0
  simp only [mul_zero, add_zero] at eq
  rw [eq, add_right_comm]
  congr 1
  unfold Interface.sum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  unfold Interface.residual faceOffset
  ring

variable {ι : Type} {tile : ι → UnitSquare} {d : TransportDirection}
  {a t B ρ h p D M L η τ κ : ℝ} {i j : ℤ} {f g : ℤ → ι} {w : ℝ → ℝ}

/-- The error here is independent of the number of columns. -/
theorem height_loss (P : PairRows tile d a D t B ρ h p i j f g)
    (C : Accuracy τ ρ η κ) (tiny : 2 * B ≤ η / 64)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (W : Padded w D M L) (s : ℝ) :
    (P.data C tiny hd W).loss (M * s) ≤
      12 * L * B + 32 * B ^ 2 + 2 * |M * s - rise w a h (level tile d ∘ g) i j| := by
  let R := P.data C tiny hd W
  have sm : 2 * B ≤ 1 / 640 := by linarith [C.bounds.1, C.narrow, C.small]
  have N := P.neighbors C tiny hd W
  have off (k) (hk : k ∈ R.indices) :
      let T := R.tiles k
      |T.base.center.1 - T.left.center.1 - (1 - p)| ≤ 2 * B ∧
        |T.right.center.1 - T.base.center.1 - p| ≤ 2 * B := by
    simp only [R, PairRows.data, triple, transverse_center]
    exact ⟨(P.offsets hk).1.offset, (P.offsets hk).2.offset⟩
  obtain ⟨tan, dev⟩ := P.deviation C tiny hd W sm 0
  simp only [abs_zero, mul_zero, add_zero] at dev
  have shift := N.index_error.trans (mul_le_mul_of_nonneg_left tan W.nonneg)
  have faceSum : (∑ k ∈ R.indices, |faceOffset (R.tiles k).right|) ≤ 4 * B := by
    apply le_trans (b := ∑ k ∈ Finset.Icc i j, 2 * (tile (g k)).inclination)
    · apply Finset.sum_le_sum
      intro k hk
      have ang := (d.abs_sectionTile_angle _).trans_le ((P.upper.tilt k hk).trans sm)
      simpa only [R, PairRows.data, triple, d.abs_sectionTile_angle] using faceOffset_bound ang
    rw [← Finset.mul_sum]
    linarith only [P.upper.total]
  have one := (N.shift_sum faceOffset).trans (mul_le_mul_of_nonneg_left faceSum W.nonneg)
  have two := (R.correction_bound off 0).trans
    (mul_le_mul_of_nonneg_left dev (mul_nonneg zero_le_two P.nonneg))
  have drift : |R.drift + rise w a h (level tile d ∘ g) i j| ≤ L * (4 * B) + 2 * B * (8 * B) := by
    have eq : rise w a h (level tile d ∘ g) i j =
        R.sum (fun T => T.right.center.2 - T.left.center.2) := by
      simp only [rise, R, PairRows.data, Interface.sum, triple, level_center, Function.comp_apply]
    rw [eq, identity R (by ring)]
    exact (abs_add_le ..).trans (add_le_add one two)
  let y := rise w a h (level tile d ∘ g) i j
  have cost : |R.drift + M * s| ≤ L * (4 * B) + 2 * B * (8 * B) + |M * s - y| := by
    rw [show R.drift + M * s = R.drift + y + (M * s - y) by ring]
    exact (abs_add_le ..).trans (add_le_add drift le_rfl)
  change |R.shift| + 2 * |R.drift + M * s| ≤ 12 * L * B + 32 * B ^ 2 + 2 * |M * s - y|
  linarith only [shift, cost]

end SquarePacking.Deficiency.MovingWindows
