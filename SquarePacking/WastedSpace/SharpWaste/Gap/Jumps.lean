module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Neighbors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An unweighted jump bound for all valid contacts
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

private theorem center (q : UnitSquare) : q.center ∈ q.closedTile :=
  q.openTile_subset_closedTile q.center_mem_openTile

/-- The sum of the local error envelopes on any finite set of centres
is bounded independently of the number of tiles. -/
theorem center_bill {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (hl : 0 ≤ L)
    (S : Finset (Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ)))) :
    ∑ i ∈ S, wasteAt P.pinwheelCompletion (P.pinwheelCompletion i).center ≤
      (diskArea 12).toReal * P.waste := by
  let q := P.pinwheelCompletion
  let U := (⋃ i, (q i).closedTile)ᶜ
  have hd := P.pinwheelCompletion_disjoint hl hl
  have sum : (∑ i ∈ S, localWaste U 10 (q i).center) ≤ diskArea 12 * ENNReal.ofReal P.waste := by
    have tot := tsum_tile_sup_localWaste_le q hd U 10
    rw [show volume U = ENNReal.ofReal P.waste from P.volume_pinwheelCompletion_uncovered hl,
      show (10 : ℝ) + 1 + 1 = 12 by norm_num] at tot
    apply le_trans _ tot
    rw [tsum_eq_iSup_sum]
    exact le_iSup_of_le S (Finset.sum_le_sum fun i _ => le_iSup₂_of_le _ (center (q i)) le_rfl)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (diskArea_ne_top _)
    ENNReal.ofReal_ne_top) sum
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (P.waste_nonneg hl hl),
    ENNReal.toReal_sum (fun i _ => localWaste_ne_top U 10 (q i).center)] at h
  exact h

/-- The first factor of Cauchy–Schwarz in the unused direction. This
bound applies to the original contacts, without a lower length cutoff. -/
theorem jumps_le :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L η δ : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      0 < δ → δ ≤ Real.pi / 8 → ∀ F : Family P.pinwheelCompletion η,
      F.jumps δ ≤ C * P.waste := by
  classical
  obtain ⟨c,pc,near⟩ := exists_near_capField_error
  let B := 2 * (diskArea 5).toReal * (2 * c)
  have nb : 0 ≤ B := by unfold B; positivity
  refine ⟨B * (diskArea 12).toReal + 1,by positivity,?_⟩
  intro n L η δ P hl hp hs F
  let q := P.pinwheelCompletion
  have hd := P.pinwheelCompletion_disjoint hl hl
  let S := F.keys.image Contact.lower
  let I := Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))
  have map : Set.MapsTo (Contact.lower (ι := I)) (F.keys : Set (Contact I)) (S : Set I) := by
    intro k hk
    exact Finset.mem_image_of_mem Contact.lower (show k ∈ F.keys from hk)
  unfold Family.jumps
  rw [← Finset.sum_fiberwise_of_maps_to map]
  apply le_trans _ (show B * ((diskArea 12).toReal * P.waste) ≤
    (B * (diskArea 12).toReal + 1) * P.waste by linarith [P.waste_nonneg hl hl])
  apply le_trans _ (mul_le_mul_of_nonneg_left (center_bill P hl S) nb)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let z := (q i).center
  let H := F.keys.filter fun k => k.lower = i
  have v := near q hd hp hs i z ⟨z,by change dist _ _ < 4; simp,center _⟩
  calc
    _ ≤ ∑ _k ∈ H, 2 * c * wasteAt q z := by
      refine Finset.sum_le_sum fun k hk => ?_
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hk
      have u := contact_near (F.valid k mem)
      rw [eq] at u
      have d := near q hd hp hs k.upper z ⟨_,u,center _⟩
      rw [Contact.jump,eq,abs_sub_comm]
      change |(capVector δ (q i) - capVector δ (q k.upper)).re| ≤ _
      refine (Complex.abs_re_le_norm _).trans ?_
      have tr := norm_sub_le (capField q δ z - capVector δ (q k.upper))
        (capField q δ z - capVector δ (q i))
      rw [sub_sub_sub_cancel_left] at tr
      linarith
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (contact_count hd F i) (by positivity))
        (wasteAt_nonneg _ _)

end SquarePacking.WastedSpace.SharpWaste.Gap
