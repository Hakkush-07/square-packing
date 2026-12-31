module

public import SquarePacking.SquareCovering.Sharp.FullTrace
public import SquarePacking.SquareCovering.Sharp.RatioBand
public import SquarePacking.SquareCovering.Sharp.WindowResidual
public import SquarePacking.WastedSpace.SharpWaste.PackingRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One integrable cost for the center angle and the full phase on a row -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L K M e α : ℝ}

def rowFactor (M α : ℝ) := 1 + 2 * (|variationCost M 1| + |profileCost M α 1|)

theorem rowFactor_pos (M α : ℝ) : 0 < rowFactor M α := by unfold rowFactor; positivity

/-- The last term counts the switch from the product phase to the sum. -/
def rowFitCost (t : Fin n → UnitSquare) (L K M e α : ℝ) (z : Point) :=
  3 * boxCost t L K z + |reference t L z - (modelFrame t L z M e).angle| +
    (e * rowFactor M α * boxError t L K z (100 * M / e) + e ^ 2 * traceCost t L (M / e) z)

theorem rowFitCost_nonneg (t : Fin n → UnitSquare) (L M α : ℝ) (hk : 0 ≤ K) (he : 0 < e)
    (z : Point) : 0 ≤ rowFitCost t L K M e α z := by
  have a := cost_nonneg t L hk z
  have b := rowFactor_pos M α
  have g := boxError_nonneg t L hk z (100 * M / e)
  have j : 0 ≤ traceCost t L (M / e) z := integral_nonneg fun _ => norm_nonneg _
  unfold rowFitCost
  positivity

def rowConstant (K M α : ℝ) :=
  (3 + 20 * M) * ((1 + kernelVariation) * 9 * K * (diskArea 12).toReal) +
    (rowFactor M α * (200 * M) ^ 2 * massFactor K + 8 * M)

theorem rowConstant_pos (hk : 0 ≤ K) (hm : 0 < M) (α : ℝ) : 0 < rowConstant K M α := by
  have := variation_nonneg
  have := rowFactor_pos M α
  have := weight_pos hk
  unfold rowConstant massFactor
  positivity

theorem row_fit_cost (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hk : 0 ≤ K) (h : Control t L (fun p => K * density t L 12 p))
    (hm : 0 < M) (he : 0 < e) (he' : e ≤ 1) (α : ℝ) :
    Integrable (rowFitCost t L K M e α) ∧
      (∫ z, rowFitCost t L K M e α z) ≤ rowConstant K M α * (n - L ^ 2 : ℝ) / e := by
  let E := (n : ℝ) - L ^ 2
  have ne : 0 ≤ E := sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl)
  obtain ⟨idn, eq⟩ := density_integral c hl 12
  have iw : Integrable (boxCost t L K) := idn.const_mul _
  obtain ⟨ia, ea⟩ := integral_mean_error (reference_smooth t L) iw
    (fun p => (angle_fields c hl h p).2.1) (by positivity : 0 < 20 * M / e)
  obtain ⟨ib, eb⟩ := moving_error c hl K (by positivity : 0 ≤ 100 * M / e)
  obtain ⟨it, et⟩ := trace_mass c hl opt (div_pos hm he)
  have ix : Integrable (fun z => 3 * boxCost t L K z +
      |reference t L z - boxMean z (20 * M / e) (reference t L)|) := (iw.const_mul 3).add ia
  have iy : Integrable (fun z => e * rowFactor M α * boxError t L K z (100 * M / e) +
      e ^ 2 * traceCost t L (M / e) z) := (ib.const_mul _).add (it.const_mul _)
  refine ⟨ix.add iy, ?_⟩
  unfold rowFitCost
  simp only [modelFrame]
  rw [integral_add ix iy, integral_add (iw.const_mul _) ia, integral_add (ib.const_mul _)
    (it.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, eb]
  have nw : 0 ≤ ∫ p, boxCost t L K p :=
    integral_nonneg (cost_nonneg t L hk)
  have first : 3 * (∫ p, boxCost t L K p) ≤ 3 / e * (∫ p, boxCost t L K p) :=
    mul_le_mul_of_nonneg_right ((le_div_iff₀ he).mpr (by linarith)) nw
  have last : e ^ 2 * (∫ z, traceCost t L (M / e) z) ≤ 8 * M / e * E := by
    apply (mul_le_mul_of_nonneg_left et (sq_nonneg e)).trans
    rw [← mul_assoc, ← mul_div_assoc (8 : ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ he.le he' (n := 2))) ne
  apply (add_le_add (add_le_add first ea) (add_le_add le_rfl last)).trans_eq
  unfold boxCost rowConstant massFactor weight E
  rw [integral_const_mul, eq]
  field_simp
  ring

end SquarePacking.SquareCovering.Sharp
