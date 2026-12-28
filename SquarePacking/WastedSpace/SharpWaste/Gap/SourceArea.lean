module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TileSource
public import SquarePacking.WastedSpace.SharpWaste.Gap.FixedMaterial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Replacing the phase rate on the board with a low slope and a binary history -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real FourAngles

variable {n : ℕ} {L x a γ p δ σ : ℝ} {P : Packing (Fin n) L L}

def sourceError (P : Packing (Fin n) L L) (δ σ γ : ℝ) (z : Point) :=
  |actualSource P γ δ z - phaseSource P γ δ z| +
    |phaseSource P γ δ z - (phaseSource P γ σ z +
      (1 - cos γ) * high P .vertical |γ| z)|

theorem sourceError_measurable (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ slopeCutoffAngle)
    (shape : PhaseAngles P δ σ γ) : Measurable (sourceError P δ σ γ) := by
  have cap : δ ≤ π / 8 := by unfold slopeCutoffAngle at hs; linarith [pi_pos]
  have sub : σ ≤ δ := by linarith [shape.2.1,shape.2.2.1]
  have hd := P.pinwheelCompletion_disjoint hl hl
  have a := (field_regular hd hp cap).2.1.continuous.measurable
  have b := (window_source_regular hd hp hs .vertical).1.continuous.measurable
  have c := (phase_source_regular (P := P) (γ := γ) hl hp cap).continuous.measurable
  have d := (phase_source_regular (P := P) (γ := γ) hl shape.1
    (sub.trans cap)).continuous.measurable
  have h := ((((measurable_const (a := sin γ)).mul a).sub b).sub c).norm.add
    (c.sub (d.add ((measurable_const (a := 1 - cos γ)).mul
      (high_measurable P .vertical |γ|)))).norm
  convert h using 1
  funext z
  simp only [sourceError,actualSource,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,Real.norm_eq_abs]

theorem sourceError_bound (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ slopeCutoffAngle)
    (shape : PhaseAngles P δ σ γ) (z : Point) : sourceError P δ σ γ z ≤ 12 := by
  have cap : δ ≤ π / 8 := by unfold slopeCutoffAngle at hs; linarith [pi_pos]
  have half : δ ≤ 1 / 2 := by unfold slopeCutoffAngle at hs; linarith [pi_le_four]
  have sub : σ ≤ δ := by linarith [shape.2.1,shape.2.2.1]
  have hd := P.pinwheelCompletion_disjoint hl hl
  have v {d : ℝ} (pd : 0 < d) (sd : d ≤ δ) :
      |capVelocity P.pinwheelCompletion d z| ≤ 1 :=
    ((field_regular hd pd (sd.trans cap)).2.2 z).2.trans (by linarith)
  have rate {d : ℝ} (pd : 0 < d) (sd : d ≤ δ) : |phaseSource P γ d z| ≤ 2 := by
    have h := slope_lipschitz γ (capVelocity P.pinwheelCompletion d z) 0
    rw [show slopePhase γ 0 = 0 by simp [slopePhase],sub_zero,sub_zero] at h
    exact h.trans (by simpa using mul_le_mul_of_nonneg_left (v pd sd) zero_le_two)
  have w := (window_source_regular hd hp hs .vertical).2 z
  have a : |actualSource P γ δ z| ≤ 4 := by
    unfold actualSource
    apply (abs_sub ..).trans
    rw [abs_mul]
    have y := (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one γ)).trans (v hp le_rfl)
    rw [abs_le] at w
    exact (add_le_add y (abs_le.mpr (show -(3 : ℝ) ≤ _ ∧ _ ≤ 3 from
      ⟨by linarith only [w],by linarith only [w]⟩))).trans_eq (by norm_num)
  have b : |(1 - cos γ) * high P .vertical |γ| z| ≤ 2 := by
    unfold high highBit
    split
    · rw [mul_one,abs_le]
      constructor <;> linarith [neg_one_le_cos γ,cos_le_one γ]
    simp
  unfold sourceError
  apply (add_le_add (abs_sub ..) (abs_sub ..)).trans
  apply (add_le_add (add_le_add a (rate hp le_rfl))
    (add_le_add (rate hp le_rfl) ((abs_add_le ..).trans (add_le_add (rate shape.1 sub) b)))).trans
  norm_num

/-- The same integral pays for both comparisons. This includes the
uncovered part of the board and uses no smoothness of the raw indicator. -/
theorem source_area :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L δ σ γ : ℝ} (P : Packing (Fin n) L L),
    0 ≤ L → 0 < δ → δ ≤ slopeCutoffAngle → PhaseAngles P δ σ γ →
      (∫⁻ z in rect L L, ENNReal.ofReal (sourceError P δ σ γ z)) ≤
        ENNReal.ofReal (C * P.waste) := by
  obtain ⟨A,pa,tile⟩ := source_at_tile
  refine ⟨A * (diskArea 200).toReal + 12,by positivity,?_⟩
  intro n L δ σ γ P hl hp hs shape
  obtain ⟨ms,cs⟩ := seams_size P hl
  let g := fun z => ENNReal.ofReal (A * wasteAt P.pinwheelCompletion z)
  let h := (seams P).indicator fun _ => ENNReal.ofReal 12
  have mh : Measurable h := measurable_const.indicator ms
  have bound : ∀ z ∈ rect L L, ENNReal.ofReal (sourceError P δ σ γ z) ≤ g z + h z := by
    intro z hz
    by_cases miss : z ∈ seams P
    · apply le_add_left
      rw [show h z = _ from indicator_of_mem miss _]
      exact ENNReal.ofReal_le_ofReal (sourceError_bound hl hp hs shape z)
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show z ∈ ⋃ i, (P.tile i).openTile from
      Classical.byContradiction fun no => miss ⟨hz,no⟩)
    have rawEq : raw P.tile (TransportDirection.vertical.physical z) =
        (P.tile i).inclination := tileField_of_mem P.tile P.disjoint _ hi
    apply le_add_right
    unfold sourceError high
    rw [rawEq]
    exact ENNReal.ofReal_le_ofReal
      (tile P hl hp hs shape i z ((P.tile i).openTile_subset_closedTile hi))
  apply (setLIntegral_mono' (measurableSet_Icc.prod measurableSet_Icc) bound).trans
  apply (setLIntegral_le_lintegral (rect L L) _).trans
  rw [lintegral_add_right _ mh]
  have seam : (∫⁻ z, h z) = ENNReal.ofReal (12 * P.waste) := by
    unfold h
    rw [lintegral_indicator ms,setLIntegral_const,cs,
      ENNReal.ofReal_mul (by norm_num)]
  have cost : (∫⁻ z, g z) ≤ ENNReal.ofReal (A * ((diskArea 200).toReal * P.waste)) :=
    ThreeAngles.area_error P hl pa .vertical
  apply (add_le_add cost seam.le).trans
  have nw := P.waste_nonneg hl hl
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_mul,mul_assoc]

end SquarePacking.WastedSpace.SharpWaste.Gap
