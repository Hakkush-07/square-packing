module

public import SquarePacking.CubePacking.SixFace
public import SquarePacking.Deficiency.WallSequence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! # Cubic deficiency from the planar wall bound

Only the one-plane replay is needed. The normalized cubic deficiency may
diverge, so we state the lower bound both eventually and in the extended reals.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped ENNReal

namespace SquarePacking.CubePacking

/-- Every coefficient strictly below (39/28) times the planar constant works
for the first deletion count that permits compression, for all large grids. -/
theorem eventually_lt_deficiency_ratio (plane : SixFace.Replay .onePlane)
    {a : ℝ} (ha : a < 39 / 28 * Deficiency.Wall.critical) :
    ∀ᶠ k : ℕ in atTop, a < (packingDeficiency k : ℝ) / (k : ℝ) ^ (3 / 8 : ℝ) := by
  obtain ⟨b, hab, hb⟩ := exists_between
    (show 28 / 39 * a < Deficiency.Wall.critical by linarith)
  have lower : IsBoundedUnder (· ≥ ·) atTop Deficiency.Coefficients.normalized :=
    isBoundedUnder_of_eventually_ge (a := (0 : ℝ))
      (Eventually.of_forall fun k => by unfold Deficiency.Coefficients.normalized; positivity)
  have planar := eventually_lt_of_lt_liminf
    (hb.trans_le Deficiency.WallSequence.critical_le_liminf) lower
  have growth : Tendsto (fun k : ℕ => (k : ℝ) ^ (3 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have error : Tendsto (fun k : ℕ => 34391 / (k : ℝ) ^ (3 / 8 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop growth
  have gap : 0 < 19500 * b - 14000 * a := by linarith
  filter_upwards [eventually_ge_atTop 2, planar, error.eventually (gt_mem_nhds gap)]
    with k hk bound small
  have hk' : 0 < k := by omega
  have pos := Real.rpow_pos_of_pos (show 0 < (k : ℝ) by exact_mod_cast hk') (3 / 8 : ℝ)
  have transfer : 19500 * (SquarePacking.packingDeficiency k : ℝ) <
      14000 * (packingDeficiency k : ℝ) + 34391 := by
    rw [SquarePacking.packingDeficiency_eq_cStar_add_one hk',
      packingDeficiency_eq_cStar_add_one hk']
    exact_mod_cast cStar_transfer_onePlane plane hk
  unfold Deficiency.Coefficients.normalized at bound
  apply (lt_div_iff₀ pos).mpr
  linarith only [(lt_div_iff₀ pos).mp bound, (div_lt_iff₀ pos).mp small, transfer]

/-- This lower limit requires neither a planar limit nor a cubic upper estimate. -/
theorem deficiency_liminf_onePlane (plane : SixFace.Replay .onePlane) :
    ENNReal.ofReal (39 / 28 * Deficiency.Wall.critical) ≤
      liminf (fun k : ℕ => ENNReal.ofReal
        ((packingDeficiency k : ℝ) / (k : ℝ) ^ (3 / 8 : ℝ))) atTop := by
  by_contra! low
  obtain ⟨b, small, big⟩ := exists_between low
  apply small.not_ge
  refine le_liminf_of_le (h := ?_)
  filter_upwards [eventually_lt_deficiency_ratio plane (ENNReal.toReal_lt_of_lt_ofReal big)]
    with k hk
  exact (ENNReal.ofReal_toReal (ne_top_of_lt big)).symm.le.trans (ENNReal.ofReal_le_ofReal hk.le)

end SquarePacking.CubePacking
