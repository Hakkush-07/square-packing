module

public import SquarePacking.SquareCovering.Sharp.CoverQuadrature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two ends of a staggered slab for the covering flow -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {n : ℕ} {tiles : Fin n → UnitSquare} {L δ η ρ κ τ K a b l r s u z A B D M R : ℝ}
    {d : TransportDirection} {H w : ℝ → ℝ} {α : Type*} {S : Finset α} {I : α → BoardIndex n}
    {x : α → ℝ}
variable {t r₀ u₀ : ℝ}

theorem oriented_average (tiles : Fin n → UnitSquare) (L δ : ℝ) (d : TransportDirection)
    (p : Point) : -d.sign * component tiles L δ d p =
      ∫ z, angleKernel z * orientedRaw tiles L δ d (d.physical p - z) := by
  change -d.sign * average tiles L (signedCap δ) (d.physical p) = _
  rw [average_eq, Measure.volume_eq_prod,
    ← integral_sub_left_eq_self _ ((volume : Measure ℝ).prod volume) (d.physical p),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [sub_sub_cancel,orientedRaw]
  ring

theorem PricedRow.endpoint {v : Point → ℝ} {t₀ c y r : ℝ}
    (F : TransverseFlow v t₀) (speed : ∀ p, ‖v p‖ ≤ 1)
    (rowP : PricedRow tiles L d I S x (F.position c a) D t B l r₀ u₀ ρ A H)
    (cover : Covers tiles (rect L L)) (hl : 0 ≤ L)
    (W : Padded w D M R) (tiny : B ≤ 1 / 64)
    (hp : 0 ≤ δ) (hs : δ ≤ Real.pi / 8) (small : B ≤ δ)
    (time : |y - c| ≤ 1 / 8) (row : |y - t| ≤ 3 / 8) :
    |M * |wallMean F a w D M (component tiles L δ d) y - r| -
      abs ((∑ i ∈ S, w (x i) * Real.tan (d.sectionTile (complete tiles L (I i))).angle) -
        M * (-d.sign * r))| ≤
        (R + 15 * δ) * B := by
  let b := F.position y a
  let P := fun z : ℝ => d.physical (b + z, y)
  have avg : |wallMean F a w D M (component tiles L δ d) y - r| =
      |wallMean F a w D M (fun p => -d.sign * component tiles L δ d p) y - (-d.sign * r)| := by
    unfold wallMean weightedMean
    simp_rw [show ∀ x q : ℝ, w x * (-d.sign * q) = -d.sign * (w x * q) by intros; ring]
    rw [integral_const_mul, mul_div_assoc, ← mul_sub, abs_mul,
      show |-d.sign| = 1 by cases d <;> norm_num [TransportDirection.sign], one_mul]
  rw [avg, ← abs_of_pos W.pos, ← abs_mul, abs_of_pos W.pos, mul_sub, wallMean,
    weightedMean, mul_div_cancel₀ _ W.pos.ne']
  apply (abs_abs_sub_abs_le ..).trans
  rw [sub_sub_sub_cancel_right]
  simp_rw [oriented_average]
  apply kernel_mean W.toSectionWeight (P := P)
    (d.physical.continuous.comp ((continuous_const.add continuous_id').prodMk continuous_const))
    (oriented_measurable tiles L) (oriented_bound tiles L hp d)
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
  exact rowP.signed cover hl W tiny hp hs small xu yu

end SquarePacking.SquareCovering.Sharp
