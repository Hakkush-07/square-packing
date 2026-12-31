module

import Mathlib.Analysis.Real.Pi.Bounds

public import SquarePacking.SquareCovering.Sharp.Diagonal
public import SquarePacking.SquareCovering.Sharp.TileMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two directions of the local phase test with one excess budget -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L K e M α R : ℝ} {z : Point}
  {i : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))}

/-- Charge the smooth reference and the overlap error to a single moving square. -/
def boxError (t : Fin n → UnitSquare) (L K : ℝ) (z : Point) (r : ℝ) :=
  (∫ p in box z r, boxCost t L K p) + ∫ p in box z r, density t L 12 p

theorem moving_error (c : Covers t (rect L L)) (hl : 0 ≤ L) (K : ℝ) (hr : 0 ≤ R) :
    Integrable (fun z => boxError t L K z R) ∧
      (∫ z, boxError t L K z R) = (2 * R) ^ 2 *
        (((1 + kernelVariation) * 9 * K + 1) * ((diskArea 12).toReal * (n - L ^ 2 : ℝ))) := by
  obtain ⟨iw, ew⟩ := density_integral c hl 12
  obtain ⟨ib, eb⟩ := integral_moving_box (continuous_density ..).measurable iw hr
  obtain ⟨ic, ec⟩ := moving_cost c hl K hr
  refine ⟨ic.add ib, ?_⟩
  unfold boxError
  rw [integral_add ic ib, ec, eb, ew]
  ring

theorem boxError_bounds (t : Fin n → UnitSquare) (L : ℝ) (z : Point) (hk : 0 ≤ K) {r : ℝ}
    (hr : r ≤ R) : (∫ p in box z r, boxCost t L K p) ≤ boxError t L K z R ∧
      (∫ p in box z r, density t L 12 p) ≤ boxError t L K z R := by
  have n₁ := cost_nonneg t L hk
  have n₂ (p) : 0 ≤ density t L 12 p := ENNReal.toReal_nonneg
  have sub : box z r ≤ᵐ[volume] box z R := Filter.Eventually.of_forall (box_mono z hr)
  exact ⟨(setIntegral_mono_set (integrableOn_box (cost_continuous t L K) z R)
    (ae_of_all _ n₁) sub).trans (le_add_of_nonneg_right (integral_nonneg n₂)),
    (setIntegral_mono_set (integrableOn_box (continuous_density ..) z R)
    (ae_of_all _ n₂) sub).trans (le_add_of_nonneg_left (integral_nonneg n₁))⟩

def modelFrame (t : Fin n → UnitSquare) (L : ℝ) (z : Point) (M e : ℝ) : UnitSquare :=
  ⟨z, boxMean z (20 * M / e) (reference t L)⟩

def momentBound (M W : ℝ) := (localCount 1).toReal * ((13 + 80 * M) * W)

def variationCost (M W : ℝ) := 2 * Real.pi * (W + momentBound M W) + 8 * momentBound M W

/-- All lines are included. The unit phase uses open tiles on their boundaries. -/
structure ModelEstimates {ι : Type*} (tile : ι → UnitSquare) (frame : UnitSquare)
    (M e W : ℝ) : Prop where
  variation : ∀ d, ∃ B, VariationBound (rotatedPhase tile frame d) (3 * M / e) B ∧
    e * (∫ x in spanI (3 * M / e), B x) ≤ variationCost M W
  test : ∀ {a b : ℝ → ℂ}, DiagonalTest (3 * M / e) e a → DiagonalTest (3 * M / e) e b →
    ‖∫ p in box 0 (3 * M / e), diagonalResidual a b
      (rotatedPhase tile frame .horizontal ∘ Prod.swap) (rotatedPhase tile frame .vertical) p‖ ≤
      diagonalCost (3 * M / e) e * (momentBound M W + 3 * W)

theorem local_inputs (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hk : 0 ≤ K) (h : Control t L (fun p => K * density t L 12 p))
    (hm : 10 ≤ M) (he : 0 < e) (he' : e ≤ 1)
    (low : boxError t L K z (100 * M / e) ≤ Real.pi / 96)
    (hi : z ∈ (complete t L i).closedTile) (small : (complete t L i).inclination ≤ Real.pi / 16) :
    ModelEstimates (complete t L) (modelFrame t L z M e) M e
      (boxError t L K z (100 * M / e)) := by
  let r := 20 * M / e
  let R := 3 * M / e
  let f := modelFrame t L z M e
  let W := boxError t L K z (100 * M / e)
  let w := ∫ p in box z r, boxCost t L K p
  have mp : 0 < M := by linarith
  have rp : 0 < r := by unfold r; positivity
  have bp : 0 ≤ R := by unfold R; positivity
  have large : 200 ≤ r := (le_div_iff₀ he).mpr (by linarith)
  have rel : 20 * R = 3 * r := by unfold R r; ring
  have buf : 2 * R + 2 ≤ r := by linarith
  have sub : r ≤ 100 * M / e := div_le_div_of_nonneg_right (by linarith) he.le
  have nw : 0 ≤ w := integral_nonneg (cost_nonneg t L hk)
  have sw : w ≤ W := (boxError_bounds t L z hk sub).1
  have sd := (boxError_bounds t L z hk (show 2 * R + 1 ≤ 100 * M / e by linarith)).2
  obtain ⟨s, mem⟩ := box_list c hl opt z bp
  have m : (∑ j ∈ s, (e * |(complete t L j).signedAngle - f.angle| +
      ((complete t L j).signedAngle - f.angle) ^ 2)) ≤ momentBound M W := by
    refine (tile_moments c hl opt hk h rp he.le s
      (fun j hj => tile_inside_box buf _ ((mem j).mp hj))
      (fun j hj => common_branch c hl hk h (by positivity) buf (sw.trans low)
        hi small j ((mem j).mp hj))).trans ?_
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    change (e + 4 + 4 * e * r) * w + 8 * w ^ 2 ≤ (13 + 80 * M) * W
    have eq : 4 * e * r = 80 * M := by unfold r; field_simp; ring
    rw [eq]
    have lw : w ≤ 1 := sw.trans (low.trans (by linarith [Real.pi_lt_four]))
    apply le_trans _ (mul_le_mul_of_nonneg_left sw (show 0 ≤ 13 + 80 * M by positivity))
    nlinarith only [mul_le_mul_of_nonneg_right he' nw, mul_le_mul_of_nonneg_right lw nw]
  constructor
  · intro d
    obtain ⟨B, v, cost⟩ := profile_variation c hl f d bp mem
    refine ⟨B, v, (mul_le_mul_of_nonneg_left cost he.le).trans ?_⟩
    have a : e * ∑ j ∈ s, |(complete t L j).signedAngle - f.angle| ≤ momentBound M W := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (sq_nonneg _)).trans m
    have b := (mul_le_of_le_one_left (integral_nonneg
      (show ∀ p, 0 ≤ density t L 12 p from fun _ => ENNReal.toReal_nonneg)) he').trans sd
    rw [mul_add, mul_left_comm e, mul_add, mul_left_comm e]
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add b a) (by positivity))
      (mul_le_mul_of_nonneg_left a (by norm_num))
  · intro a b ha hb
    exact (diagonal c hl f bp he.le he' mem ha hb).trans (mul_le_mul_of_nonneg_left
      (add_le_add m (mul_le_mul_of_nonneg_left sd (by norm_num))) (diagonalCost_pos ..).le)

end SquarePacking.SquareCovering.Sharp
