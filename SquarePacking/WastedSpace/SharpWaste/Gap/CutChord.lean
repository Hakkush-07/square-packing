module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Corners
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Exact endpoint formula for cutting a unit chord -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Fourier

def chordMoment (s : Set ℝ) := frequency 1 * ∫ t in s, mode 1 t

theorem chord_interval {a b : ℝ} (ab : a ≤ b) :
    chordMoment (Icc a b) = gridPhase b - gridPhase a := by
  have nz : frequency 1 ≠ 0 := by simp [frequency,Real.pi_pos.ne']
  rw [chordMoment,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ab,
    integral_mode_eq one_ne_zero,mul_div_cancel₀ _ nz]
  simp only [mode,one_mul]

def chordEnd (u a : ℝ) :=
  (Ioo u (u + 1)).indicator (fun t => gridPhase t - gridPhase u) a

private theorem end_closed {u a : ℝ} (inside : a ∈ Icc u (u + 1)) :
    chordEnd u a = gridPhase a - gridPhase u := by
  rcases inside.1.eq_or_lt with rfl|left
  · simp [chordEnd]
  rcases inside.2.eq_or_lt with rfl|right
  · simp [chordEnd,gridPhase_add,show gridPhase 1 = 1 by simpa using gridPhase_intCast 1]
  exact indicator_of_mem (show a ∈ Ioo u (u + 1) from ⟨left,right⟩) _

/-- The equality includes cuts through a tile vertex. In particular, a
whole unit chord costs zero even with either or both endpoints removed. -/
theorem cut_chord (u : ℝ) {a b : ℝ} (ab : a ≤ b) :
    chordMoment (Icc a b ∩ Ioo u (u + 1)) = chordEnd u b - chordEnd u a := by
  by_cases left : b < u
  · have empty : Icc a b ∩ Ioo u (u + 1) = ∅ :=
      eq_empty_of_forall_notMem fun _ h => (not_lt_of_ge (h.1.2.trans left.le)) h.2.1
    simp [empty,chordMoment,chordEnd,not_lt_of_ge left.le,not_lt_of_ge (ab.trans left.le)]
  by_cases right : u + 1 < a
  · have empty : Icc a b ∩ Ioo u (u + 1) = ∅ :=
      eq_empty_of_forall_notMem fun _ h => (not_lt_of_ge (right.le.trans h.1.1)) h.2.2
    simp [empty,chordMoment,chordEnd,not_lt_of_ge right.le,not_lt_of_ge (right.le.trans ab)]
  have lo := le_of_not_gt left
  have hi := le_of_not_gt right
  have overlap : max a u ≤ min b (u + 1) :=
    max_le (le_min ab hi) (le_min lo (by linarith))
  have eq : chordMoment (Icc a b ∩ Ioo u (u + 1)) =
      chordMoment (Icc (max a u) (min b (u + 1))) := by
    rw [← Icc_inter_Icc]
    exact congrArg (frequency 1 * ·)
      (setIntegral_congr_set (EventuallyEqSet.rfl.inter Ioo_ae_eq_Icc))
  have L : chordEnd u a = gridPhase (max a u) - gridPhase u := by
    rcases le_total u a with h|h
    · rw [max_eq_left h,end_closed ⟨h,hi⟩]
    simp [chordEnd,max_eq_right h,not_lt_of_ge h]
  have R : chordEnd u b = gridPhase (min b (u + 1)) - gridPhase u := by
    rcases le_total b (u + 1) with h|h
    · rw [min_eq_left h,end_closed ⟨lo,h⟩]
    simp [chordEnd,min_eq_right h,not_lt_of_ge h,gridPhase_add,
      show gridPhase 1 = 1 by simpa using gridPhase_intCast 1]
  rw [eq,chord_interval overlap,L,R,sub_sub_sub_cancel_right]

theorem clipped_box (u v : ℝ) {a b j k : ℝ} (ab : a ≤ b) (jk : j ≤ k) :
    moment ((Icc a b ×ˢ Icc j k) ∩ (Ioo u (u + 1) ×ˢ Ioo v (v + 1))) =
      (chordEnd u b - chordEnd u a) * (chordEnd v k - chordEnd v j) := by
  have split : planeMode 1 1 = fun z => mode 1 z.1 * mode 1 z.2 := by
    ext z
    simp only [planeMode,Int.cast_one,mul_comm]
  rw [← cut_chord u ab,← cut_chord v jk,prod_inter_prod,moment,split,
    Measure.volume_eq_prod,setIntegral_prod_mul,chordMoment,chordMoment]
  ring

end SquarePacking.WastedSpace.SharpWaste.Gap
