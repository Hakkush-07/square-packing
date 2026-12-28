module

public import SquarePacking.WastedSpace.SharpWaste.Charging.PairInterface
public import SquarePacking.WastedSpace.SharpWaste.Charging.UpperLift
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring

/-! # Summing the inclination and phase errors of the selected upper tiles
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {tile : ι → UnitSquare} {d : TransportDirection}
    {A : Finset ι} {a b t B ρ h p D M L η δ : ℝ} {i j k : ℤ}
    {f g : ℤ → ι} {w : ℝ → ℝ}

namespace PairRows

variable (P : PairRows tile d a D t B ρ h p i j f g)
    {τ κ : ℝ} (C : Accuracy τ ρ η κ) (tiny : 2 * B ≤ η / 64)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (W : Padded w D M L)

include P

theorem nonneg : 0 ≤ B :=
  (abs_nonneg _).trans (P.low i (Finset.left_mem_Icc.mpr P.band.order)).1

theorem slopes (small : 2 * B ≤ 1 / 640) :
    (∑ k ∈ Finset.Icc (i - 1) j, |Real.tan (d.sectionTile (tile (g k))).angle|) ≤ 4 * B := by
  apply le_trans (b := 2 * ∑ k ∈ Finset.Icc (i - 1) j, (tile (g k)).inclination)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have u := Finset.single_le_sum (f := fun l => (tile (g l)).inclination)
      (fun _ _ => UnitSquare.inclination_nonneg _) hk
    have b := (d.abs_sectionTile_angle _).trans_le (u.trans P.extra)
    simpa only [d.abs_sectionTile_angle] using
      (tangent_error b (by linarith : 2 * B ≤ 1 / 2)).1
  linarith [P.extra]

include C tiny hd W in
theorem deviation (small : 2 * B ≤ 1 / 640) (s : ℝ) :
    let R := P.data C tiny hd W
    (∑ k ∈ R.indices, |Real.tan (R.tiles k).right.angle|) ≤ 4 * B ∧
      R.sum (Interface.deviations s) ≤ 8 * B + 2 * D * |s| := by
  intro R
  let H := fun k => |Real.tan (d.sectionTile (tile (g k))).angle|
  have sum {e : ℤ → ℤ} (inj : Function.Injective e)
      (inset : ∀ k ∈ Finset.Icc i j, e k ∈ Finset.Icc (i - 1) j) :
      (∑ k ∈ Finset.Icc i j, H (e k)) ≤ 4 * B := by
    apply le_trans _ (P.slopes small)
    exact Finset.sum_le_sum_of_injOn e inj.injOn (Finset.image_subset_iff.mpr inset)
      (fun _ _ => le_rfl) (fun _ _ _ => abs_nonneg _)
  have right := sum Function.injective_id (fun k hk => Finset.Icc_subset_Icc (by omega) le_rfl hk)
  have left := sum (e := fun k => k - 1) (fun _ _ h => sub_left_inj.mp h) (fun _ => previous)
  refine ⟨right, ?_⟩
  apply le_trans (b := ∑ k ∈ Finset.Icc i j, (H (k - 1) + |s| + (H k + |s|)))
  · apply Finset.sum_le_sum
    intro k hk
    apply (mul_le_of_le_one_left (add_nonneg (abs_nonneg _) (abs_nonneg _)) (R.range k hk).2).trans
    exact add_le_add (abs_sub ..) (abs_sub ..)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  change (∑ k ∈ Finset.Icc i j, H k) ≤ 4 * B at right
  linarith only [left, right, mul_le_mul_of_nonneg_right P.band.count (abs_nonneg s)]

include hd in
theorem lift {u v s H : ℝ} (small : 2 * B ≤ 1 / 640) (left : u ≤ a + 1) (right : a + D - 1 ≤ v)
    (slow : (v - u) * |s| ≤ 1 / 8) {c : ℂ} (unit : ‖c‖ = 1)
    (fit : (∫ x in Icc u v, sectionError (phaseSection tile d (t + 1 / 2)) c s x) ≤ H) :
    ∃ z : ℝ, (∑ k ∈ Finset.Icc i j, |Interface.residual z s (d.sectionTile (tile (g k)))|) ≤
      H + 12 * B + D * |s| := by
  obtain ⟨z, cost⟩ := upper_lift hd P.upper.once (P.samples left right small) slow unit
  refine ⟨z,cost.trans
    (le_trans (add_le_add fit (show _ ≤ 12 * B + D * |s| from ?_)) (by linarith))⟩
  simp only [Function.comp_apply, d.abs_sectionTile_angle]
  apply le_trans (b := ∑ k ∈ Finset.Icc i j, (6 * (tile (g k)).inclination + |s|))
  · apply Finset.sum_le_sum
    intro k _
    have nn := (tile (g k)).inclination_nonneg
    linarith only [mul_le_mul_of_nonneg_right Real.pi_lt_four.le
      (add_nonneg nn (div_nonneg (abs_nonneg s) (by norm_num : (0:ℝ) ≤ 4)))]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  linarith only [P.upper.total, mul_le_mul_of_nonneg_right P.band.count (abs_nonneg s)]

end PairRows

end SquarePacking.WastedSpace.SharpWaste.Charging
