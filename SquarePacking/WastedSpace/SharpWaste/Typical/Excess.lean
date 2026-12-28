module

public import SquarePacking.WastedSpace.SharpWaste.Spans.CellValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Concentration of a nonnegative cost on the entering labels
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Typical

open Spans Charging Filter

/-- A bound on the positive excess over the mean controls even a set
chosen after inspecting the profiles. -/
def Excess (c : ℝ → ℝ) (a L E : ℝ) : Prop :=
  (∫⁻ y, ENNReal.ofReal (c y - a)) ≤ ENNReal.ofReal (E * L)

theorem excess_of_mean {c : ℝ → ℝ} {a b L q E : ℝ} {X : Set ℝ}
    (mc : Measurable c) (nc : ∀ y, 0 ≤ c y) (na : 0 ≤ a) (nb : 0 ≤ b)
    (nl : 0 ≤ L) (nq : 0 ≤ q) (ne : 0 ≤ E) (size : volume X ≤ ENNReal.ofReal (q * L))
    (mean : (∫⁻ y, ENNReal.ofReal (c y)) ≤ ENNReal.ofReal ((a + b) * L))
    (lower : ∀ y ∈ Icc 0 L, y ∉ X → a - b ≤ c y)
    (room : 2 * b + a * q ≤ E) : Excess c a L E := by
  let Y := toMeasurable volume X
  have my : MeasurableSet Y := measurableSet_toMeasurable ..
  let I := Icc 0 L
  have mi : MeasurableSet I := measurableSet_Icc
  have pt (y : ℝ) : ENNReal.ofReal (c y - a) + I.indicator (fun _ => ENNReal.ofReal a) y ≤
      ENNReal.ofReal (c y) + I.indicator (fun _ => ENNReal.ofReal b) y +
      Y.indicator (fun _ => ENNReal.ofReal a) y := by
    have sub := ENNReal.ofReal_le_ofReal (sub_le_self (c y) na)
    by_cases hy : y ∈ I
    · rw [indicator_of_mem hy,indicator_of_mem hy]
      by_cases bad : y ∈ Y
      · rw [indicator_of_mem bad]
        exact add_le_add (le_add_right sub) le_rfl
      rw [indicator_of_notMem bad,add_zero,← ENNReal.ofReal_add (nc y) nb]
      have lo := lower y hy (fun h => bad (subset_toMeasurable volume X h))
      rcases le_total a (c y) with h|h
      · rw [← ENNReal.ofReal_add (sub_nonneg.mpr h) na]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h),zero_add]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    rw [indicator_of_notMem hy,add_zero]
    exact le_add_right (le_add_right sub)
  have total := lintegral_mono (μ := volume) pt
  rw [lintegral_add_left ((mc.sub_const a).ennreal_ofReal),
    lintegral_add_right _ (measurable_const.indicator my),
    lintegral_add_left mc.ennreal_ofReal,lintegral_indicator mi,lintegral_indicator mi,
    lintegral_indicator my,setLIntegral_const,setLIntegral_const,setLIntegral_const] at total
  have vol : volume I = ENNReal.ofReal L := by
    rw [show I = Icc 0 L from rfl,Real.volume_Icc,sub_zero]
  have vy : volume Y ≤ ENNReal.ofReal (q * L) := by unfold Y; rwa [measure_toMeasurable]
  rw [vol,← ENNReal.ofReal_mul na,← ENNReal.ofReal_mul nb] at total
  unfold Excess
  apply (ENNReal.add_le_add_iff_right (show ENNReal.ofReal (a * L) ≠ ∞ from
    ENNReal.ofReal_ne_top)).mp
  apply total.trans
  apply (add_le_add (add_le_add mean le_rfl) (mul_le_mul_right vy _)).trans
  rw [← ENNReal.ofReal_mul na,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [mul_le_mul_of_nonneg_right room nl])

theorem Excess.control {c : ℝ → ℝ} {a L E : ℝ} (h : Excess c a L E)
    (S : Set ℝ) :
    (∫⁻ y in S, ENNReal.ofReal (c y)) ≤ ENNReal.ofReal a * volume S + ENNReal.ofReal (E * L) := by
  rw [← setLIntegral_const]
  unfold Excess at h
  refine le_trans ?_ (add_le_add le_rfl ((setLIntegral_le_lintegral S _).trans h))
  rw [← lintegral_add_left measurable_const]
  apply lintegral_mono
  intro y
  exact le_trans (ENNReal.ofReal_le_ofReal (show c y ≤ a + (c y - a) by linarith))
    (ENNReal.ofReal_add_le ..)

theorem Excess.upper {c : ℝ → ℝ} {a L q ε : ℝ} (h : Excess c a L (q * ε))
    (mc : Measurable c) (pe : 0 < ε) :
    ∃ X : Set ℝ, volume X ≤ ENNReal.ofReal (q * L) ∧ ∀ y ∉ X, c y ≤ a + ε := by
  obtain ⟨X,_,vol,g⟩ := width_markov (mc.sub_const a).ennreal_ofReal pe
    (h.trans_eq (congrArg ENNReal.ofReal (mul_right_comm q ε L)))
  exact ⟨X,vol,fun y hy => by
    linarith only [(ENNReal.ofReal_le_ofReal_iff pe.le).mp (g y hy)]⟩

end SquarePacking.WastedSpace.SharpWaste.Typical
