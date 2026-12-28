module

public import SquarePacking.WastedSpace.SharpWaste.Charging.ChordRow
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring

/-! # Discrete weight mass and signed endpoint quadrature

The remainder in integrated units is proportional to the inclination
budget, including for a row of budget zero.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι α : Type*} {tile : ι → UnitSquare} {d : TransportDirection}
    {I : α → ι} {S : Finset α} {x : α → ℝ} {w : ℝ → ℝ} {a t B D M L δ : ℝ}

theorem raw_bound (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 ≤ δ) (d : TransportDirection) (p : Point) : |rawAngle tile δ d p| ≤ δ := by
  rw [rawAngle, abs_mul, show |-d.sign| = 1 by cases d <;> norm_num [TransportDirection.sign],
    one_mul]
  exact abs_tileField_le tile hd _ hp (fun i => abs_signedCap_le hp (tile i)) p

theorem raw_measurable
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) :
    Measurable (rawAngle tile δ d) := measurable_const.mul (measurable_tileField tile hd _)

namespace ChordRow

variable (R : ChordRow tile d I S x a D t B)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (W : Padded w D M L) (tiny : B ≤ 1 / 64)

include R W in
theorem weight {u z : ℝ} (hu : |u - a| ≤ 1) {i} (hi : i ∈ S)
    (hz : z ∈ coreChord tile d (I i) u) : |w z - w (x i)| ≤ L := by
  apply W.slow
  apply abs_le.mpr
  constructor <;> linarith only [hz.1, hz.2, (tile (I i)).inclination_nonneg,
    abs_le.mp (R.sample i hi), abs_le.mp hu]

include R hd W tiny

theorem mass : |M - ∑ i ∈ S, w (x i)| ≤ S.card * L + 6 * B := by
  obtain ⟨l,r,sub,C⟩ := R.cores hd tiny (u := a) (by simp)
  have mass : (∫ z, w z) = M :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero W.support).symm.trans W.mass
  have bd (z) : |w z| ≤ 1 := (abs_of_nonneg (W.range z).1).trans_le (W.range z).2
  rw [← mass]
  apply (C.compare W.int (fun z h => W.zero z (mt (@sub z) h)) zero_le_one bd
    (fun i _ => bd (x i)) (e := fun _ => L) (fun _ _ => W.nonneg)
    (fun _ hi _ hz => R.weight W (by simp) hi hz)).trans
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  linarith only [R.total]

theorem raw (hp : 0 ≤ δ) (hs : δ ≤ Real.pi / 8) (small : B ≤ δ)
    {u y : ℝ} (hu : |u - a| ≤ 1) (hy : |y - t| ≤ 2 / 5) :
    |(∫ z in Icc 0 D, w z * rawAngle tile δ d (d.physical (u + z, y))) -
      ∑ i ∈ S, w (x i) * Real.tan (d.sectionTile (tile (I i))).angle| ≤
        (L + 15 * δ) * B := by
  obtain ⟨l,r,sub,C⟩ := R.cores hd tiny hu
  let g := fun z => rawAngle tile δ d (d.physical (u + z, y))
  let v := fun i => w (x i) * Real.tan (d.sectionTile (tile (I i))).angle
  let e := fun i => (L + 3 * δ) * (tile (I i)).inclination
  have ig : Integrable (fun z => w z * g z) :=
    W.int.mul_bdd ((raw_measurable hd).comp
      (d.physical.continuous.comp ((continuous_const.add continuous_id').prodMk
        continuous_const)).measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ => raw_bound hd hp d _)
  have bd (z v : ℝ) : |w z * v| ≤ |v| := by
    rw [abs_mul, abs_of_nonneg (W.range z).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (W.range z).2
  have tang (i) (hi : i ∈ S) := tangent_error
    ((d.abs_sectionTile_angle _).trans_le ((R.tilt i hi).trans small)) (by
      linarith [Real.pi_lt_four] : δ ≤ 1 / 2)
  have cap (i) (hi : i ∈ S) : |v i| ≤ 2 * δ := by
    apply (bd _ _).trans
    apply (tang i hi).1.trans
    rw [d.abs_sectionTile_angle]
    linarith [R.tilt i hi]
  have core (i) (hi : i ∈ S) (z) (hz : z ∈ coreChord tile d (I i) u) :
      |w z * g z - v i| ≤ e i := by
    let q := tile (I i)
    let θ := (d.sectionTile q).angle
    have eq : g z = θ := by
      unfold g rawAngle
      rw [tileField_of_mem tile hd _ (R.inside tiny hy i hi z hz),
        Function.comp_apply, signedCap_eq hs ((R.tilt i hi).trans small)]
      cases d <;> simp [θ, q, TransportDirection.sectionTile, TransportDirection.sign,
        UnitSquare.canonical, UnitSquare.swapAxes]
    rw [eq, show w z * θ - v i = (w z - w (x i)) * θ + w (x i) * (θ - Real.tan θ)
      by unfold v θ q; ring]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    apply (add_le_add (mul_le_mul_of_nonneg_right (R.weight W hu hi hz) (abs_nonneg θ))
      ((bd _ _).trans (tang i hi).2)).trans
    simp only [θ, q, e, d.abs_sectionTile_angle, add_mul, le_refl]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc 0 D)
    (fun z h => by rw [W.support _ h, zero_mul])]
  apply (C.compare ig (fun z h => by rw [W.zero _ (mt (@sub z) h), zero_mul])
    (by positivity : 0 ≤ 2 * δ) (fun z => (bd _ _).trans ((raw_bound hd hp d _).trans
      (by linarith))) cap (e := e)
    (fun i _ => mul_nonneg (by linarith [W.nonneg]) (tile (I i)).inclination_nonneg) core).trans
  unfold e
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left R.total W.nonneg,
    mul_le_mul_of_nonneg_left R.total hp]

end ChordRow

end SquarePacking.WastedSpace.SharpWaste.Charging
