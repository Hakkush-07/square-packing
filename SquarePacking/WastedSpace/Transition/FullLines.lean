module

public import SquarePacking.WastedSpace.Transition.WrappedCost
public import SquarePacking.WastedSpace.Transition.WallMasks
import Mathlib.Tactic.Linarith

/-! # Wrapped launch coordinates separated from the parallel slit mask -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste
variable {k n : ℕ} {r t s : ℝ}

/-- Restricting the phase integral to the physical board loses at most
the speed error, since the comparison density vanishes outside. -/
private theorem outside_cost (hr : 0 ≤ r) (ht : 0 < t)
    (P : Packing (Fin n) (k + r) (k + r)) (d : TransportDirection) (x : ℝ) :
    lineLoss P.pinwheelCompletion d t x ≤ ENNReal.ofReal (profile P d t 0 x) +
      lineMass d (speedError P t (cappedTilt P t)) x := by
  let L := (k : ℝ) + r
  have hl : 0 ≤ (k : ℝ) + r := by positivity
  let v := speedError P t (cappedTilt P t)
  have mv : Measurable (fun y => v (d.physical (x,y))) :=
    (measurable_speedError P hl ht.le (measurable_cappedTilt P t)).comp
      (d.physical.continuous.measurable.comp (measurable_const.prodMk measurable_id))
  unfold lineLoss lineMass profile
  rw [phase_integral P d hl ht.le le_rfl, ← lintegral_indicator measurableSet_Icc,
    ← lintegral_add_right _ mv]
  apply lintegral_mono
  intro y
  dsimp only
  by_cases h : y ∈ Icc 0 L
  · rw [indicator_of_mem h]
    exact le_add_right le_rfl
  have out (i : Fin n) : d.physical (x,y) ∉ (P.tile i).openTile := by
    intro hi
    have mem := P.contained i ((P.tile i).openTile_subset_closedTile hi)
    apply h
    cases d
    · exact mem.2
    · exact mem.1
  rw [indicator_of_notMem h, zero_add]
  simp only [v, speedError, cappedTilt, P.weightDensity_of_outside _ out,
    zero_pow (by decide : 2 ≠ 0), zero_div, ENNReal.ofReal_zero, tsub_zero, le_refl]

/-- Outside an exceptional set of controlled width, every physically
wrapped section has a whole neighborhood free of the parallel mask. -/
theorem full_lines :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {k n : ℕ} {r t : ℝ},
    0 ≤ r → r ≤ 1 / 4 → 0 < t → t ≤ η →
    ∀ (P : Packing (Fin n) (k + r) (k + r)) (d : TransportDirection),
    ∃ X : Set ℝ, MeasurableSet X ∧
      volume X ≤ ENNReal.ofReal (C * (P.waste / t + t * P.waste ^ 2)) ∧
      ∀ x ∈ Icc 0 (k + r), 1 ≤ lineEnergy d (actualTilt P) x → x ∉ X →
        ∀ w > (0 : ℝ), ∀ y, |y - x| ≤ w → mask (profile P d t 0) w y = 0 := by
  obtain ⟨A,pa,raw⟩ := wrapped_cost
  obtain ⟨C,_,η,pc,_,pe,phase⟩ := phase_bound
  obtain ⟨H,ph,err⟩ := exists_speedError_bound
  refine ⟨12 * (A+C+H), min η (1/2), by positivity, by positivity, ?_⟩
  intro k n r t hr hu ht hv P d
  let L := (k : ℝ) + r
  have hl : 0 ≤ (k : ℝ) + r := by positivity
  have hn := P.waste_nonneg hl hl
  let U := P.waste / t + t * P.waste ^ 2
  have nu : 0 ≤ U := by unfold U; positivity
  obtain ⟨pt,small⟩ := le_min_iff.mp hv
  obtain ⟨s,hs,loss,_⟩ := phase hr ht pt P d
  let J := profile P d t s
  let K := profile P d t 0
  let X := {x ∈ Icc 0 L | 1 ≤ lineEnergy d (actualTilt P) x ∧ K x < 1/2}
  have hq : ContDiff ℝ 1 (gridPhaseRate d P.pinwheelCompletion t) :=
    (contDiff_gridPhaseRate d _ (P.pinwheelCompletion_disjoint hl hl) ht.le).of_le (by simp)
  have mx : MeasurableSet X := measurableSet_Icc.inter
    ((measurableSet_le measurable_const (measurable_lineMass d
      (((measurable_actualTilt P).pow_const 2).ennreal_ofReal))).inter
      (measurableSet_lt (continuous_loss hq hl).measurable measurable_const))
  refine ⟨X,mx,?_,?_⟩
  case refine_2 =>
    intro x hx high outside w pw y near
    apply le_antisymm _ ((mask_regular K pw).range y).1
    exact le_of_not_gt fun h => outside ⟨hx,high,mask_away K pw h near⟩
  obtain ⟨m,mm,fee,weak⟩ := raw hr ht small hs.le P d
  let v := speedError P t (cappedTilt P t)
  have mv : Measurable v := measurable_speedError P hl ht.le (measurable_cappedTilt P t)
  have charge := err P hl ht small (measurable_cappedTilt P t)
  rw [missedTilt_self, mul_zero, add_zero] at charge
  have cost (x) (hx : x ∈ X) : ENNReal.ofReal (1 / 12) ≤
      m x + (defect r (J x) + lineMass d v x) := by
    rcases lt_or_ge (J x) (1 / 4) with low | high
    · exact le_add_right ((ENNReal.ofReal_le_ofReal (by norm_num)).trans (weak x hx.2.1 low))
    apply le_add_left
    by_cases mid : J x ≤ 2 / 3
    · exact le_add_right (ENNReal.ofReal_le_ofReal (le_min (by linarith) (by linarith)))
    apply le_add_left
    have line : ENNReal.ofReal (J x) ≤ lineLoss P.pinwheelCompletion d t x := by
      unfold J profile
      rw [phase_integral P d hl ht.le hs.le]
      exact setLIntegral_le_lintegral _ _
    have le : ENNReal.ofReal (J x) ≤ lineMass d v x + ENNReal.ofReal (1/2) := by
      rw [add_comm]
      exact (line.trans (outside_cost hr ht P d x)).trans
        (add_le_add (ENNReal.ofReal_le_ofReal hx.2.2.le) le_rfl)
    have h := tsub_le_iff_right.mpr le
    rw [← ENNReal.ofReal_sub _ (by norm_num)] at h
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans h
  have paid : (∫⁻ _ in X, ENNReal.ofReal (1 / 12)) ≤ ENNReal.ofReal ((A+C+H) * U) := by
    apply (setLIntegral_mono' mx cost).trans
    rw [lintegral_add_left mm, lintegral_add_right _ (measurable_lineMass d mv)]
    have sub : X ⊆ Icc 0 L := fun _ h => h.1
    have b : (∫⁻ x, lineMass d v x) ≤ ENNReal.ofReal (H * t * P.waste) := by
      rw [lintegral_lineMass d mv]
      exact charge
    apply (add_le_add ((setLIntegral_le_lintegral X _).trans fee)
      (add_le_add ((lintegral_mono_set sub).trans loss)
        ((setLIntegral_le_lintegral X _).trans b))).trans
    change ENNReal.ofReal (A * (P.waste / t)) + (ENNReal.ofReal (C * U) +
      ENNReal.ofReal (H * t * P.waste)) ≤ _
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ C * U) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have low : t * P.waste ≤ P.waste / t :=
      (le_div_iff₀ ht).mpr (by
        nlinarith [mul_le_mul_of_nonneg_right (show t ^ 2 ≤ 1 by nlinarith) hn])
    unfold U
    linarith only [mul_le_mul_of_nonneg_left low ph.le,
      show 0 ≤ (A+H) * (t * P.waste ^ 2) by positivity]
  rw [setLIntegral_const] at paid
  change volume X ≤ ENNReal.ofReal (12 * (A+C+H) * U)
  rw [show 12 * (A + C + H) * U = ((A+C+H) * U) / (1 / 12) by ring,
    ENNReal.ofReal_div_of_pos (by norm_num)]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  rwa [mul_comm]

end SquarePacking.WastedSpace.Transition
