module

public import SquarePacking.WastedSpace.SharpWaste.Charging.LocalCover
public import SquarePacking.WastedSpace.SharpWaste.Charging.Pitch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Quantitative continuation at a staggered junction

Test the square of side ρ/8 just below and to the right of
the lower tile's upper corner. Its area forces a new center.
A second tile in the same candidate box would violate separation.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {X Y : ι → ℝ} {G : ι → Prop} {h ρ : ℝ} {i j : ι}

private theorem corner (P : Patch X Y G h) (hi : G i) (hj : G j)
    (pr : 0 < ρ) (sr : ρ ≤ 1 / 10) (small : 64 * h < ρ ^ 2)
    (xi : X i = 0) (yi : Y i = 0) (off : X j ∈ Icc ρ (1 - ρ))
    (height : Y j ∈ Icc (3 / 4) (5 / 4)) :
    ∃ k, G k ∧ X k ∈ Icc (1 - 2 * h) (1 + ρ / 4 + h) ∧
      Y k ∈ Icc (-ρ / 4 - h) (Y j - 1 + 2 * h) := by
  have nh := P.nonneg
  have sh : 64 * h < ρ := by nlinarith
  have v := (P.sep hi hj (by rintro rfl; linarith [height.1])).resolve_left (by
    rw [xi, sub_zero, abs_of_pos (pr.trans_le off.1)]
    linarith [off.2])
  rw [yi, sub_zero, abs_of_pos (by linarith [height.1])] at v
  obtain ⟨k, hk, x, y⟩ := P.fill (1 / 2 + ρ / 8) (1 / 2 + ρ / 4)
    (1 / 2 - ρ / 4) (1 / 2 - ρ / 8) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith only [small])
  have left : 0 < X k - X i := by linarith [x.1]
  have low : 0 < Y j - Y k := by linarith [y.2]
  have a : |Y k - Y i| < 1 - 2 * h := by
    apply abs_lt.mpr
    constructor <;> linarith [y.1, y.2]
  have dist := (P.sep hi hk (by rintro rfl; linarith)).resolve_right a.not_ge
  rw [abs_of_pos left, xi, sub_zero] at dist
  have b : |X j - X k| < 1 - 2 * h := by
    apply abs_lt.mpr
    constructor <;> linarith [x.2, off.1, off.2]
  have gap := (P.sep hk hj (by rintro rfl; linarith)).resolve_left b.not_ge
  rw [abs_of_pos low] at gap
  exact ⟨k, hk, ⟨dist, by linarith [x.2]⟩, ⟨by linarith [y.1], by linarith⟩⟩

/-- One step controls all three contacts and leaves a new staggered
pair, with row roles reversed. The input allows a coarse seed height. -/
theorem Patch.junction (P : Patch X Y G h) (hi : G i) (hj : G j)
    (pr : 0 < ρ) (sr : ρ ≤ 1 / 10) (small : 64 * h < ρ ^ 2)
    (xi : X i = 0) (yi : Y i = 0) (off : X j ∈ Icc ρ (1 - ρ))
    (height : Y j ∈ Icc (3 / 4) (5 / 4)) :
    ∃ k, G k ∧ X k - X j ∈ Icc (ρ / 2) (1 - ρ / 2) ∧
      |Y j - 1| ≤ 4 * h / ρ ∧ |X k - 1| ≤ 4 * h / ρ ∧
      |Y j - Y k - 1| ≤ 4 * h / (ρ / 2) := by
  obtain ⟨k, hk, x, y⟩ := corner P hi hj pr sr small xi yi off height
  have nh := P.nonneg
  have sh : 64 * h < ρ := by nlinarith
  have xk : |X k| ≤ 2 := abs_le.mpr ⟨by linarith [x.1], by linarith [x.2]⟩
  have yk : |Y k| ≤ 2 := abs_le.mpr
    ⟨by linarith [y.1], by linarith [y.2, height.2]⟩
  have xj : |X j| ≤ 2 := abs_le.mpr ⟨by linarith [off.1], by linarith [off.2]⟩
  have yj : |Y j| ≤ 2 := abs_le.mpr ⟨by linarith [height.1], by linarith [height.2]⟩
  have ax : |X i| ≤ 2 := by rw [xi]; norm_num
  have ay : |Y i| ≤ 2 := by rw [yi]; norm_num
  have dx : X k - X j ∈ Icc (ρ / 2) (1 - ρ / 2) :=
    ⟨by linarith [x.1, off.2], by linarith [x.2, off.1]⟩
  refine ⟨k, hk, dx, ?_, ?_, ?_⟩
  · have c := P.pitch hi hj pr (by linarith) (by linarith) ax xj ay yj
      (abs_le.mpr ⟨by linarith [off.1], by linarith [off.2]⟩)
      (by linarith [height.1]) (by linarith [height.2])
    rwa [yi, sub_zero] at c
  · have c := P.swap.pitch hi hk pr (by linarith) (by linarith) ay yk ax xk
      (abs_le.mpr ⟨by linarith [y.1], by linarith [y.2, height.2]⟩)
      (by linarith [x.1]) (by linarith [x.2])
    rwa [xi, sub_zero] at c
  exact P.pitch hk hj (half_pos pr) (by linarith) (by linarith) xk xj yk yj
    (abs_le.mpr ⟨by linarith [dx.2], by linarith [dx.1]⟩)
    (by linarith [y.2]) (by linarith [height.2, y.1])

end SquarePacking.WastedSpace.SharpWaste.Charging
