module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Erased
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Restoring the neighborhood of the high tiles
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter ThreeAngles

/-- The low field is obtained by taking the taper width σ above twice
the low tilt and below the high one. The extra area multiplier is only
quadratic in the radius, independently of the arrangement of the tiles. -/
theorem restore_near_high :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L δ t P r σ : ℝ} (Q : Packing (Fin n) L L),
      0 ≤ L → 0 < δ → δ ≤ Real.pi / 8 → 0 ≤ t → t < P → 0 < σ → σ ≤ P → 1 ≤ r →
      SingleHigh Q.pinwheelCompletion δ t P →
    ∀ (d : TransportDirection) (Z : Set Point), MeasurableSet Z →
      (∀ z ∈ Z, ∃ j, (Q.pinwheelCompletion j).inclination = P ∧
        (disk (d.physical z) r ∩ (Q.pinwheelCompletion j).closedTile).Nonempty) →
      velocityMass Q.pinwheelCompletion (slopeWeight σ) d Z ≤
        ENNReal.ofReal (C * σ / (P - t)) * (diskArea (r + 10) * ENNReal.ofReal Q.waste) := by
  obtain ⟨A,pa,localCost⟩ := mixed_waste
  obtain ⟨K,pk,rate⟩ := bounded_rate
  refine ⟨2 * K * A,by positivity,?_⟩
  intro n L δ t P r σ Q hl pd hs nt sep ps sp big single d Z mz near
  let tile := Q.pinwheelCompletion
  let U := (⋃ i, (tile i).closedTile)ᶜ
  have hd := Q.pinwheelCompletion_disjoint hl hl
  have pos := sub_pos.mpr sep
  let B := 2 * K * A * σ / (P - t)
  have pb : 0 < B := by unfold B; positivity
  have cost : (∫⁻ z, ENNReal.ofReal B * localWaste U (r + 10) (d.physical z)) =
      ENNReal.ofReal B * (diskArea (r + 10) * ENNReal.ofReal Q.waste) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,d.lintegral_physical,
      lintegral_localWaste,show volume U = _ from Q.volume_pinwheelCompletion_uncovered hl]
  rw [← cost]
  apply le_trans _ (setLIntegral_le_lintegral Z _)
  apply setLIntegral_mono' mz
  intro z hz
  by_cases hit : ∃ i, (tile i).inclination ≤ t ∧
      (disk (d.physical z) 1 ∩ (tile i).closedTile).Nonempty
  · obtain ⟨i,lo,hi⟩ := hit
    have mix : Mixed tile t P r (d.physical z) :=
      ⟨⟨i,lo,hi.mono (inter_subset_inter (disk_mono _ big) Subset.rfl)⟩,near z hz⟩
    have waste := localCost tile hd pd hs nt single _ mix
    have v := rate tile hd _ _ (by positivity : 0 ≤ 2 * σ) (abs_slopeWeight_le ps)
      (d.physical z) (d.physical (0, 1)) (by rw [d.physical.norm_map,Prod.norm_mk]; norm_num)
    rw [← ENNReal.ofReal_toReal (localWaste_ne_top U (r + 10) (d.physical z)),
      ← ENNReal.ofReal_mul pb.le]
    apply ENNReal.ofReal_le_ofReal
    apply v.trans
    unfold B
    rw [div_mul_eq_mul_div,le_div_iff₀ pos]
    change P - t ≤ A * (localWaste U (r + 10) (d.physical z)).toReal at waste
    linarith only [mul_le_mul_of_nonneg_left waste (show 0 ≤ 2 * K * σ by positivity)]
  have zero := erased_zero hd (slopeWeight σ) (d.physical z) (fun i hi => by
    have h := (single.2.2 i).resolve_left (fun lo => hit ⟨i,lo,hi⟩)
    exact slopeWeight_zero ps (h.symm ▸ sp))
  rw [zero]
  simp

end SquarePacking.WastedSpace.SharpWaste.Gap
