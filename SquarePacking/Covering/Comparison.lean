module

public import SquarePacking.Covering.Bounded
public import SquarePacking.Covering.Transfer
import SquarePacking.Deficiency.Thresholds.Basic

/-! # The fraction of the deletion threshold certified by savings

Even the best unrestricted cover gives a vanishing fraction of the
first successful deletion count if the savings stay bounded.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology

namespace SquarePacking.Covering

theorem saving_ratio {C : ℝ} (bound : ∀ k : ℕ, 0 < k → saving k univ ≤ C) :
    Tendsto (fun k : ℕ => saving k univ / (packingDeficiency k : ℝ)) atTop (𝓝 0) := by
  have grows : Tendsto packingDeficiency atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ Deficiency.tendsto_cStar
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [packingDeficiency_eq_cStar_add_one hk]
    exact Nat.le_succ _
  have limit : Tendsto (fun k : ℕ => C / (packingDeficiency k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp grows)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds limit ?_ ?_
  · exact Eventually.of_forall fun k =>
      div_nonneg (saving_nonneg (Nat.cast_nonneg k) _) (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with k hk
    exact div_le_div_of_nonneg_right (bound k hk) (by positivity)

theorem saving_ratio_of_bands {A : ℝ} (ha : 1 ≤ A) (tests : BandEstimates univ A) :
    Tendsto (fun k : ℕ => saving k univ / (packingDeficiency k : ℝ)) atTop (𝓝 0) :=
  saving_ratio fun _ hk => bounded_of_bands ha tests (Nat.cast_pos.mpr hk)

end SquarePacking.Covering
