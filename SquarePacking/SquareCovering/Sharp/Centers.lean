module

public import SquarePacking.SquareCovering.Sharp.AngleModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exceptional centers for the mean angle, multiplicity and both flatness tests -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L K e δ α τ T R : ℝ} {z : Point}
  {i : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))}

def weight (K : ℝ) := (1 + kernelVariation) * 9 * K + 1

def massFactor (K : ℝ) := weight K * (diskArea 12).toReal

theorem weight_pos (hk : 0 ≤ K) : 0 < weight K := by
  have := variation_nonneg
  unfold weight
  positivity

theorem boxError_eq (t : Fin n → UnitSquare) (L K : ℝ) (z : Point) (r : ℝ) :
    boxError t L K z r = weight K * ∫ p in box z r, density t L 12 p := by
  unfold boxError boxCost weight
  rw [integral_const_mul, add_mul _ 1, one_mul]

def centerCost (K α τ : ℝ) := (2000 ^ 2 / τ + 404 / α) * massFactor K

structure GoodCenter (t : Fin n → UnitSquare) (L K e α τ : ℝ) (z : Point) : Prop where
  low : boxError t L K z (1000 / e) ≤ τ
  point : 2 * boxCost t L K z ≤ α * e / 2
  near : ∀ i, z ∈ (complete t L i).closedTile → (complete t L i).inclination ≤ Real.pi / 16 →
    |(complete t L i).signedAngle - (modelFrame t L z 10 e).angle| ≤ α * e / 2

private theorem centered_arithmetic {m w a : ℝ} (he : 0 < e) (he' : e ≤ 1)
    (ha : 0 < α) (ht : 0 < τ) (hw : 0 ≤ w) (le : w ≤ m) (a₀ : a ≤ 20 * 10 / e * w) :
    (2 * (1000 / e)) ^ 2 * m / τ + (2 * w + a) / (α * e / 2) ≤
      (2000 ^ 2 / τ + 404 / α) * m / e ^ 2 := by
  have b : (2 * w + a) * e ≤ 202 * m := by
    have n := (le_div_iff₀ he).mp (show a ≤ 20 * 10 * w / e by
      rw [← div_mul_eq_mul_div]; exact a₀)
    linarith only [n, mul_le_mul_of_nonneg_left he' hw, le]
  apply le_trans (b := (2 * (1000 / e)) ^ 2 * m / τ + (202 * m / e) / (α * e / 2))
  · exact add_le_add le_rfl (div_le_div_of_nonneg_right ((le_div_iff₀ he).mpr b) (by positivity))
  apply le_of_eq
  field_simp
  ring

theorem good_centers (c : Covers t (rect L L)) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (h : Control t L (fun p => K * density t L 12 p))
    (he : 0 < e) (he' : e ≤ 1) (ha : 0 < α) (ht : 0 < τ) :
    ∃ S : Set Point, MeasurableSet S ∧
      volume S ≤ ENNReal.ofReal (centerCost K α τ * (n - L ^ 2 : ℝ) / e ^ 2) ∧
      ∀ z ∉ S, GoodCenter t L K e α τ z := by
  let w := boxCost t L K
  let r := 20 * 10 / e
  let a z := |reference t L z - boxMean z r (reference t L)|
  have nw := cost_nonneg t L hk
  obtain ⟨idn, edn⟩ := density_integral c hl 12
  have iw : Integrable w := idn.const_mul _
  obtain ⟨ib, eb⟩ := moving_error c hl K (by positivity : 0 ≤ 1000 / e)
  obtain ⟨ia, ea⟩ := integral_mean_error (reference_smooth t L) iw
    (fun p => (angle_fields c hl h p).2.1) (by unfold r; positivity : 0 < r)
  have is : Integrable (fun z => 2 * w z + a z) := (iw.const_mul 2).add ia
  obtain ⟨S, ms, sz, keep⟩ := discard_large_cost ((ib.div_const τ).add (is.div_const (α * e / 2)))
    (fun z => add_nonneg (div_nonneg (boxError_nonneg t L hk _ _) ht.le)
      (div_nonneg (add_nonneg (mul_nonneg (by norm_num) (nw z)) (abs_nonneg _)) (by positivity)))
  refine ⟨S, ms, sz.trans (ENNReal.ofReal_le_ofReal ?_), fun z hz => ?_⟩
  · rw [integral_add' (ib.div_const _) (is.div_const _), integral_div, integral_div,
      integral_add (iw.const_mul _) ia, integral_const_mul, eb]
    have le : (∫ p, w p) ≤ massFactor K * (n - L ^ 2 : ℝ) := by
      unfold w boxCost massFactor weight
      rw [integral_const_mul, edn, mul_assoc _ (diskArea 12).toReal, add_mul _ 1, one_mul]
      exact le_add_of_nonneg_right (edn ▸ integral_nonneg (fun _ => ENNReal.toReal_nonneg))
    unfold centerCost
    rw [mul_assoc _ (massFactor K), show ((1 + kernelVariation) * 9 * K + 1) *
        ((diskArea 12).toReal * (n - L ^ 2 : ℝ)) = massFactor K * (n - L ^ 2 : ℝ) by
          unfold massFactor weight; ring]
    exact centered_arithmetic he he' ha ht (integral_nonneg nw) le ea
  · have sum := keep z hz
    have nn : 0 ≤ 2 * w z + a z :=
      add_nonneg (mul_nonneg (by norm_num) (nw z)) (abs_nonneg _)
    have low := (div_le_one ht).mp ((le_add_of_nonneg_right
      (div_nonneg nn (show 0 ≤ α * e / 2 by positivity))).trans sum)
    have top := (div_le_one (by positivity : 0 < α * e / 2)).mp
      ((le_add_of_nonneg_left (div_nonneg (boxError_nonneg t L hk _ _) ht.le)).trans sum)
    refine ⟨low, (le_add_of_nonneg_right (abs_nonneg _)).trans top, fun j hj small => ?_⟩
    apply (abs_sub_le _ (reference t L z) _).trans
    rw [abs_sub_comm _ (reference t L z)]
    exact (add_le_add ((angle_fields c hl h z).2.2 j hj |>.2
      (small.trans (by linarith [Real.pi_pos]))) (le_refl (a z))).trans
        ((add_le_add (by change w z ≤ 2 * w z; linarith [show 0 ≤ w z from nw z])
          le_rfl).trans top)

end SquarePacking.SquareCovering.Sharp
