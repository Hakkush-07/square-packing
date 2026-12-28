module

public import SquarePacking.WastedSpace.SharpWaste.Spans.PathEnergy
public import SquarePacking.WastedSpace.SharpWaste.Spans.FlowCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The error of using the actual inclination on a path
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.ThreeAngles

open Spans Charging

def SingleHigh {ι : Type} (tile : ι → UnitSquare) (δ t P : ℝ) :=
  P ≤ δ ∧ t ≤ P ∧ ∀ i, (tile i).inclination ≤ t ∨ (tile i).inclination = P

/-- No choice of a measurable closest tile is needed. At a point with no
nearby tile, both convolution components vanish. -/
theorem raw_error :
    ∃ C > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ t P : ℝ}, 0 < δ → δ ≤ Real.pi / 8 → 0 ≤ t → SingleHigh tile δ t P →
      ∀ z, ∃ θ : ℝ, (θ = 0 ∨ ∃ i, θ = (tile i).inclination) ∧ (θ ≤ t ∨ θ = P) ∧ θ ≤ P ∧
        2 * |‖capField tile δ z‖ - θ| ≤ C * wasteAt tile z := by
  obtain ⟨C,pc,near⟩ := exists_near_capField_error
  refine ⟨2 * C, by positivity, ?_⟩
  intro ι tile hd δ t P hp hs nt sep z
  by_cases meet : ∃ i, (disk z 4 ∩ (tile i).closedTile).Nonempty
  · obtain ⟨i,hi⟩ := meet
    have typ := sep.2.2 i
    have le : (tile i).inclination ≤ P := typ.elim (fun h => h.trans sep.2.1) Eq.le
    have h := (abs_norm_sub_norm_le _ _).trans (near tile hd hp hs i z hi)
    rw [norm_capVector hp hs, min_eq_left (le.trans sep.1)] at h
    exact ⟨_,.inr ⟨i,rfl⟩,typ,le,by rw [mul_assoc]; gcongr⟩
  have zero (q : UnitSquare → ℝ) : smoothComponent tile q z = 0 := by
    change (∫ y, tileField tile (q ∘ tile) y * angleKernel (z - y)) = 0
    apply integral_eq_zero_of_ae
    apply ae_of_all
    intro y
    by_cases h : angleKernel (z - y) = 0
    · exact mul_eq_zero_of_right _ h
    apply mul_eq_zero_of_left
    apply tileField_of_outside
    exact fun i hi => meet ⟨i,y,disk_mono z (by norm_num : (1 : ℝ) / 200 ≤ 4)
      (angleKernel_support z h),(tile i).openTile_subset_closedTile hi⟩
  refine ⟨0,.inl rfl,.inl nt,nt.trans sep.2.1,?_⟩
  have nz := wasteAt_nonneg tile z
  have a : signedField tile δ z = 0 := zero (signedCap δ)
  have b : capField tile δ z = 0 := by rw [capField,a,zero]; rfl
  rw [b,norm_zero,sub_zero,abs_zero,mul_zero]
  positivity

def rawFactor := Classical.choose raw_error

theorem rawFactor_pos : 0 < rawFactor := (Classical.choose_spec raw_error).1

theorem area_error {n : ℕ} {L C : ℝ} (P : Packing (Fin n) L L)
    (hl : 0 ≤ L) (pc : 0 < C) (d : TransportDirection) :
    (∫⁻ z, ENNReal.ofReal (C * wasteAt P.pinwheelCompletion (d.physical z))) ≤
      ENNReal.ofReal (C * ((diskArea 200).toReal * P.waste)) := by
  have vol := P.volume_pinwheelCompletion_uncovered hl
  obtain ⟨it,wt⟩ := integral_wasteAt _ (vol.trans_ne ENNReal.ofReal_ne_top)
  have m : Integrable (fun p => C * wasteAt P.pinwheelCompletion (d.physical p)) :=
    ((physical_volume d).integrable_comp_of_integrable it).const_mul C
  have nw := P.waste_nonneg hl hl
  rw [← ofReal_integral_eq_lintegral_ofReal m (ae_of_all _ fun p =>
    mul_nonneg pc.le ENNReal.toReal_nonneg),integral_const_mul,integral_physical,wt,vol,
    ENNReal.toReal_ofReal nw]
  have a : diskArea 10 ≤ diskArea 200 := by
    simpa using measure_mono (μ := volume) (disk_mono 0 (by norm_num : (10 : ℝ) ≤ 200))
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono (diskArea_ne_top _) a) nw) pc.le)

end SquarePacking.WastedSpace.SharpWaste.ThreeAngles
