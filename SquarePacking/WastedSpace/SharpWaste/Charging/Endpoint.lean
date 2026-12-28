module

public import SquarePacking.WastedSpace.SharpWaste.Charging.ChordEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The smoothed endpoint estimate in Appendix B.3

At either slab end the translated section lies within two fifths
of the reference row.  The bound is in integrated units.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

open scoped NNReal

variable {ι α : Type*} {tile : ι → UnitSquare} {d : TransportDirection}
    {I : α → ι} {S : Finset α} {x : α → ℝ} {w : ℝ → ℝ} {a t B D M L δ : ℝ}

theorem kernel_small {z : Point} (h : angleKernel z ≠ 0) (d : TransportDirection) :
    |(d.physical.symm z).1| ≤ 1 / 200 ∧ |(d.physical.symm z).2| ≤ 1 / 200 := by
  have mem : 0 ∈ disk z (1/200) := angleKernel_support _ (by
    change angleKernel (z - 0) ≠ 0; simpa using h)
  have f := mem_box_iff.mp (disk_subset_box _ _ mem)
  simp only [Prod.fst_zero, Prod.snd_zero, zero_sub, abs_neg] at f
  cases d
  · exact f
  · exact f.symm

theorem ChordRow.endpoint {v : Point → ℝ} {t₀ c y r : ℝ}
    (F : TransverseFlow v t₀) (speed : ∀ p, ‖v p‖ ≤ 1)
    (R : ChordRow tile d I S x (F.position c a) D t B)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (W : Padded w D M L) (tiny : B ≤ 1 / 64)
    (hp : 0 ≤ δ) (hs : δ ≤ Real.pi / 8) (small : B ≤ δ)
    (time : |y - c| ≤ 1 / 8) (row : |y - t| ≤ 3 / 8) :
    |M * |wallMean F a w D M (sectionAngle tile δ d) y - r| -
      abs ((∑ i ∈ S, w (x i) * Real.tan (d.sectionTile (tile (I i))).angle) - M * r)| ≤
        (L + 15 * δ) * B := by
  let b := F.position y a
  let P := fun z : ℝ => d.physical (b + z, y)
  rw [← abs_of_pos W.pos, ← abs_mul, abs_of_pos W.pos, mul_sub, wallMean,
    weightedMean, mul_div_cancel₀ _ W.pos.ne']
  apply (abs_abs_sub_abs_le ..).trans
  rw [sub_sub_sub_cancel_right]
  simp_rw [sectionAngle_eq]
  apply kernel_mean W.toSectionWeight (P := P)
    (d.physical.continuous.comp ((continuous_const.add continuous_id').prodMk continuous_const))
    (raw_measurable hd) (raw_bound hd hp d)
  intro z nz
  let u := d.physical.symm z
  have near := kernel_small nz d
  have lip := (F.lipschitz_trajectory (L := 1) (by simpa using speed) a).dist_le_mul y c
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at lip
  have xu : |b - u.1 - F.position c a| ≤ 1 := abs_le.mpr (by
    constructor <;> linarith only [abs_le.mp (lip.trans time), abs_le.mp near.1])
  have yu : |y - u.2 - t| ≤ 2 / 5 := abs_le.mpr (by
    constructor <;> linarith only [abs_le.mp row, abs_le.mp near.2])
  have eq (j) : P j - z = d.physical (b - u.1 + j, y - u.2) := by
    apply d.physical.symm.injective
    rw [map_sub, LinearIsometryEquiv.symm_apply_apply]
    rw [LinearIsometryEquiv.symm_apply_apply, sub_add_eq_add_sub]
    rfl
  simp_rw [eq]
  exact R.raw hd W tiny hp hs small xu yu

end SquarePacking.WastedSpace.SharpWaste.Charging
