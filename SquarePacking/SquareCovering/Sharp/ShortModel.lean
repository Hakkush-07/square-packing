module

public import SquarePacking.SquareCovering.Sharp.ShortAngles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One affine model for all nearby short traces -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L K e δ α τ T R : ℝ} {z : Point}


def shortGap (t : Fin n → UnitSquare) (L δ R α e : ℝ) :=
  shortError (verticalCharacter (complete t L)) (signedTilt t L δ) R (3 * α * e)

def shortFactor (K α : ℝ) := 8 * (|variationCost 10 1| + |profileCost 10 α 1|) * weight K

theorem shortFactor_nonneg (hk : 0 ≤ K) (α : ℝ) : 0 ≤ shortFactor K α :=
  mul_nonneg (by positivity) (weight_pos hk).le

def transverseTest (t : Fin n → UnitSquare) (L e α : ℝ) (z : Point) : Prop :=
  ∃ b : ℂ, e ^ 2 * (∫ p in box z (10 * 10 / e),
    ‖verticalCharacter (complete t L) p - b‖) ≤ α * 10 ^ 2

theorem GoodCenter.short_model (g : GoodCenter t L K e α τ z) (tol : Tolerance α τ)
    (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hk : 0 ≤ K) (h : Control t L (fun p => K * density t L 12 p))
    (he : 0 < e) (se : e ≤ 1) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (ha : 0 < α) (ha' : α ≤ 1 / 4)
    (var : ∀ y ∈ rowSpan z.1 (2 * (1 / e)), ‖vector t L δ (y, z.2) - vector t L δ z‖ ≤ α * e)
    (flat : horizontalFlat (complete t L) 10 e α z)
    (room : (T + α) * e ≤ δ / 2) (tiny : (T + α) ^ 2 * e ≤ α)
    (band : ‖vector t L δ z‖ ∈ Icc (3 * α * e) (T * e)) :
    |‖vector t L δ z‖ - abs (signedTilt t L δ z)| ≤ 2 * α * e ∧
    ¬ transverseTest t L e α z ∧
    ∀ {r : ℝ}, 0 < r → r ≤ 1 / e →
      rowMass (shortGap t L δ r α e) (2 * (1 / e)) z ≤
        shortFactor K α * r / e * ∫ p in box z (1000 / e), density t L 12 p := by
  obtain ⟨mag, err⟩ := g.short_angle c hl h he hp hs ha room tiny band
  obtain ⟨model, freq, _⟩ := g.model tol c hl opt hk h he se ha hp hs room band
  have nw := boxError_nonneg t L hk z (1000 / e)
  have low := tol.variation _ nw g.low
  obtain ⟨b, hb⟩ := flat
  refine ⟨mag, ?_, ?_⟩
  · rintro ⟨a, ha₀⟩
    exact (tol.product _ nw g.low).not_ge (model.two_flat le_rfl he ha ha' low freq b a hb ha₀)
  intro r pr sr
  let f := modelFrame t L z 10 e
  obtain ⟨a, na, dist, _⟩ := model.constant_profile (by norm_num) he ha low .vertical .horizontal
    (by intro h; cases h) (detect_horizontal le_rfl he ha ha' freq b hb)
  have tr := (model.traces (by norm_num) he (cos_modelFrame t L z (by norm_num) he) a dist).1
  let j := affinePhase f a (0, z.2)
  have nj : ‖j‖ = 1 := (norm_affinePhase ..).trans na
  have long : r + 2 * (1 / e) ≤ 10 / e := by
    linarith [show 10 * (1 / e) = 10 / e by ring, one_div_pos.mpr he]
  have near (y) (hy : y ∈ rowSpan z.1 (2 * (1 / e))) :
      |signedTilt t L δ (y, z.2) - Real.sin f.angle| ≤ 3 * α * e := by
    have a : |signedTilt t L δ (y, z.2) - signedTilt t L δ z| ≤ α * e :=
      (Complex.abs_re_le_norm _).trans (var y hy)
    exact (abs_sub_le _ (signedTilt t L δ z) _).trans ((add_le_add a err).trans_eq (by ring))
  apply (short_average (measurable_vertical (complete t L)) (fun p => norm_axialPhase ..)
    pr long near nj).trans
  have eq (x : ℝ) : sectionPhase j (Real.sin f.angle) x = affinePhase f a (x, z.2) := by
    unfold j sectionPhase
    rw [affinePhase_eq, affinePhase_eq, mul_assoc, ← gridPhase_add]
    simp only [zero_mul, zero_add, add_comm]
  simp_rw [sectionError, eq]
  have tr' := tr z.2 ⟨by change z.2 - 10 / e ≤ z.2; linarith [one_div_pos.mpr he, long],
    by change z.2 ≤ z.2 + 10 / e; linarith [one_div_pos.mpr he, long]⟩
    (rowSpan z.1 (10 / e)) Subset.rfl
  rw [variation_linear, profile_linear, ← add_mul] at tr'
  have bnd := tr'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (add_le_add (le_abs_self _) (le_abs_self _)) nw) (by norm_num))
  rw [boxError_eq] at bnd
  apply (mul_le_mul_of_nonneg_left ((le_div_iff₀' he).mpr bnd)
    (by positivity : 0 ≤ 4 * r)).trans_eq
  unfold shortFactor
  field_simp
  ring

end SquarePacking.SquareCovering.Sharp
