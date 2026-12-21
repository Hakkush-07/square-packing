module

public import SquarePacking.Finite.SixDeletions.GridMeasure
public import SquarePacking.Finite.SixDeletions.LayoutCheck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Obtaining the shallow cap test from ten segment densities

Cover the entire chord at height 5.8 by tenth-grid pieces. The area
outside the cap is exactly the part of the tile in the inset patch.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite.SixDeletions

namespace Layout

private def piece (S : Set Point) (j : ℕ) :=
  (fun x : ℝ => 10 * x - j) ⁻¹' part S 58 j

private theorem piece_volume (S : Set Point) (j : ℕ) :
    volume.real (piece S j) = (1 / 10) * fraction S 58 j := by
  have e : piece S j = (fun x : ℝ => 10 * x) ⁻¹'
      ((fun x : ℝ => x + -(j : ℝ)) ⁻¹' part S 58 j) := rfl
  rw [e, measureReal_def, Real.volume_preimage_mul_left (by norm_num),
    measure_preimage_add_right, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  norm_num [fraction, measureReal_def]

private theorem window {q : UnitSquare} (hq : WallPose q) {p : Point} (hp : p ∈ q.closedTile) :
    6 < p.1 ∧ p.1 < 9 ∧ p.2 < 9.2 := by
  obtain ⟨x, y⟩ := offset_lt hp
  rw [abs_lt] at x y
  exact ⟨by linarith [hq.2.1.1], by linarith [hq.2.1.2], by linarith [hq.2.2.2]⟩

private theorem pieces {q : UnitSquare} (hq : WallPose q) :
    chord q 5.8 = ⋃ j ∈ Finset.Ico 60 90, piece q.closedTile j := by
  have e (x : ℝ) (j : ℕ) : point 58 j (10 * x - j) = (x, 5.8) := by
    ext <;> norm_num [point]
  ext x
  simp only [mem_iUnion, Finset.mem_Ico, piece, part, mem_preimage, mem_inter_iff, e]
  constructor
  · intro hx
    have hw := window hq (show (x, 5.8) ∈ q.closedTile from hx)
    change 6 < x ∧ x < 9 ∧ _ at hw
    have l : (60 : ℝ) ≤ 10 * x := by linarith [hw.1]
    have u : 10 * x < (90 : ℕ) := by norm_num; linarith [hw.2.1]
    refine ⟨⌊10 * x⌋₊, ⟨Nat.le_floor (by norm_num; exact l),
      (Nat.floor_lt (by linarith)).mpr u⟩, ?_, hx⟩
    exact ⟨sub_nonneg.mpr (Nat.floor_le (by linarith)), by linarith [Nat.lt_floor_add_one (10 * x)]⟩
  · rintro ⟨j, _, _, hj⟩
    exact hj

private theorem line_mass {D : Data} (h : D.Dense) {q : UnitSquare} (hq : WallPose q) :
    capDensity * volume.real (chord q 5.8) ≤ score 59 90 D.along q.closedTile := by
  rw [pieces hq]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le _ _)
    (Nat.cast_nonneg _)) ?_
  rw [Finset.mul_sum]
  let f (p j : ℕ) := (D.along p j : ℝ) * fraction q.closedTile p j
  have pos (p j) : 0 ≤ f p j := mul_nonneg (Nat.cast_nonneg _) (fraction_nonneg ..)
  have sub : Finset.Ico 60 90 ⊆ Finset.range 90 :=
    fun _ hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
  refine le_trans ?_ (Finset.single_le_sum (f := fun p => ∑ j ∈ Finset.range 90, f p j)
    (fun p _ => Finset.sum_nonneg fun j _ => pos p j)
    (show 58 ∈ Finset.range 59 by simp))
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub fun j _ _ => pos 58 j)
  refine Finset.sum_le_sum fun j hj => ?_
  have low : (capDensity : ℝ) ≤ 10 * D.horizontal 58 (j % 10) := by
    exact_mod_cast h _ (Nat.mod_lt j (by decide))
  rw [piece_volume, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (fraction_nonneg ..)
  rw [Data.along, ite_eq_left (Finset.mem_Ico.mp hj), Data.H, ite_eq_left (by decide)]
  linarith

private theorem patch_complement {q : UnitSquare} (hq : WallPose q) :
    volume.real (q.closedTile ∩ patch 15 15) = 1 - volume.real (cap q 5.8) := by
  have he : q.closedTile ∩ patch 15 15 = q.closedTile \ cap q 5.8 := by
    ext p
    constructor
    · rintro ⟨hp, _, hy⟩
      exact ⟨hp, fun h => hy.1.not_gt h.2⟩
    · rintro ⟨hp, out⟩
      have lo : 5.8 ≤ p.2 := le_of_not_gt fun h => out ⟨hp, h⟩
      obtain ⟨l, u, v⟩ := window hq hp
      exact ⟨hp, ⟨by linarith, by linarith⟩, lo, by linarith⟩
  have hm : MeasurableSet (cap q 5.8) :=
    q.isClosed_closedTile.measurableSet.inter (measurable_snd measurableSet_Iio)
  have sub : cap q 5.8 ⊆ q.closedTile := inter_subset_left
  rw [he, measureReal_sdiff sub hm q.isCompact_closedTile.measure_lt_top.ne]
  simp [measureReal_def]

theorem Data.Dense.line58 {D : Data} (h : D.Dense) (q : UnitSquare) (hq : WallPose q) :
    scale * (1 - volume.real (cap q 5.8)) + capDensity * volume.real (chord q 5.8) ≤
      D.refs.wall.real q.closedTile := by
  have pos : 0 ≤ score 91 58 D.across (flip q.closedTile) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (fraction_nonneg ..)
  rw [D.wall_real q.isClosed_closedTile.measurableSet, patch_complement hq, add_comm]
  exact add_le_add ((line_mass h hq).trans (le_add_of_nonneg_right pos)) le_rfl

end Layout

end SquarePacking.Finite.SixDeletions
