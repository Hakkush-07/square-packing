module

public import SquarePacking.SquareCovering.Sharp.ChordBudget
public import SquarePacking.SquareCovering.Sharp.WindowProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weight and signed-angle quadrature on the private chords -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {n : ℕ} {tiles : Fin n → UnitSquare} {L δ η ρ κ τ K a b l r s u z A B D M R : ℝ}
    {d : TransportDirection} {H w : ℝ → ℝ} {α : Type*} {S : Finset α} {I : α → BoardIndex n}
    {x : α → ℝ}
variable {t : ℝ}

def orientedRaw (tiles : Fin n → UnitSquare) (L δ : ℝ) (d : TransportDirection) (p : Point) :=
  -d.sign * raw tiles L (signedCap δ) p

theorem oriented_measurable (tiles : Fin n → UnitSquare) (L : ℝ) :
    Measurable (orientedRaw tiles L δ d) :=
  measurable_const.mul (raw_measurable tiles L _)

theorem oriented_bound (tiles : Fin n → UnitSquare) (L : ℝ)
    (hp : 0 ≤ δ) (d : TransportDirection) (p : Point) :
    |orientedRaw tiles L δ d p| ≤ δ := by
  rw [orientedRaw,abs_mul,show |-d.sign| = 1 by cases d <;> norm_num [TransportDirection.sign],
    one_mul]
  exact abs_signedCap_le hp _

namespace PricedRow

variable (P : PricedRow tiles L d I S x a D t B l r u ρ A H)
    (c : Covers tiles (rect L L)) (hl : 0 ≤ L)
    (W : Padded w D M R) (tiny : B ≤ 1 / 64)
include P W tiny

theorem mass : |M - ∑ i ∈ S, w (x i)| ≤ S.card * R + 6 * B := by
  obtain ⟨l,r,sub,C⟩ := P.cores tiny (o := a) (by simp)
  have mass : (∫ z, w z) = M :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero W.support).symm.trans W.mass
  have bd (z) : |w z| ≤ 1 := (abs_of_nonneg (W.range z).1).trans_le (W.range z).2
  rw [← mass]
  apply (C.compare W.int (fun z h => W.zero z (mt (@sub z) h)) zero_le_one bd
    (fun i _ => bd (x i)) (e := fun _ => R) (fun _ _ => W.nonneg)
    (fun _ hi _ hz => P.toChordRow.weight W (u := a) (by simp) hi (P.inner _ hi hz))).trans
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  linarith only [P.total_trim tiny]

include c hl in
theorem signed (hp : 0 ≤ δ) (hs : δ ≤ Real.pi / 8) (small : B ≤ δ)
    {u y : ℝ} (hu : |u - a| ≤ 1) (hy : |y - t| ≤ 2 / 5) :
    |(∫ z in Icc 0 D, w z * orientedRaw tiles L δ d (d.physical (u + z, y))) -
      ∑ i ∈ S, w (x i) * Real.tan (d.sectionTile ((complete tiles L) (I i))).angle| ≤
        (R + 15 * δ) * B := by
  obtain ⟨l,r,sub,C⟩ := P.cores tiny hu
  let g := fun z => orientedRaw tiles L δ d (d.physical (u + z, y))
  let v := fun i => w (x i) * Real.tan (d.sectionTile ((complete tiles L) (I i))).angle
  let e := fun i => (R + 3 * δ) * ((complete tiles L) (I i)).inclination
  have ig : Integrable (fun z => w z * g z) :=
    W.int.mul_bdd ((oriented_measurable tiles L).comp
      (d.physical.continuous.comp ((continuous_const.add continuous_id').prodMk
        continuous_const)).measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ => oriented_bound tiles L hp d _)
  have bd (z v : ℝ) : |w z * v| ≤ |v| := by
    rw [abs_mul, abs_of_nonneg (W.range z).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (W.range z).2
  have tang (i) (hi : i ∈ S) := tangent_error
    ((d.abs_sectionTile_angle _).trans_le ((P.toChordRow.tilt i hi).trans small)) (by
      linarith [Real.pi_le_four] : δ ≤ 1 / 2)
  have cap (i) (hi : i ∈ S) : |v i| ≤ 2 * δ := by
    apply (bd _ _).trans
    apply (tang i hi).1.trans
    rw [d.abs_sectionTile_angle]
    linarith [P.toChordRow.tilt i hi]
  have core (i) (hi : i ∈ S) (z) (hz : z ∈ innerChord tiles L d H ρ (I i) u) :
      |w z * g z - v i| ≤ e i := by
    let q := (complete tiles L) (I i)
    let θ := (d.sectionTile q).angle
    have eq : g z = θ := by
      obtain ⟨j,m,eq⟩ := c.label hl (d.physical (u + z, y))
      have hit := P.unique i hi z hz hy j m
      subst j
      have val : raw tiles L (signedCap δ) (d.physical (u + z, y)) = signedCap δ q := by
        unfold raw representative
        rw [← eq]
        rfl
      unfold g orientedRaw
      rw [val, signedCap_eq hs (show q.inclination ≤ δ from
        (P.toChordRow.tilt i hi).trans small)]
      cases d <;> simp [θ, q, TransportDirection.sectionTile, TransportDirection.sign,
        UnitSquare.canonical, UnitSquare.swapAxes]
    rw [eq, show w z * θ - v i = (w z - w (x i)) * θ + w (x i) * (θ - Real.tan θ)
      by unfold v θ q; ring]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    apply (add_le_add (mul_le_mul_of_nonneg_right
      (P.toChordRow.weight W hu hi (P.inner i hi hz)) (abs_nonneg θ))
      ((bd _ _).trans (tang i hi).2)).trans
    simp only [θ, q, e, d.abs_sectionTile_angle, add_mul, le_refl]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc 0 D)
    (fun z h => by rw [W.support _ h, zero_mul])]
  apply (C.compare ig (fun z h => by rw [W.zero _ (mt (@sub z) h), zero_mul])
    (by positivity : 0 ≤ 2 * δ) (fun z => (bd _ _).trans ((oriented_bound tiles L hp d _).trans
      (by linarith))) cap (e := e)
    (fun i _ => mul_nonneg (by linarith [W.nonneg])
      ((complete tiles L) (I i)).inclination_nonneg) core).trans
  unfold e
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left P.toChordRow.total W.nonneg,
    mul_le_mul_of_nonneg_left P.toChordRow.total hp,
    mul_le_mul_of_nonneg_left (P.total_trim tiny) hp]

end PricedRow

end SquarePacking.SquareCovering.Sharp
