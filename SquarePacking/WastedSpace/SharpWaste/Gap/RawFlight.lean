module

public import SquarePacking.WastedSpace.SharpWaste.Gap.DirtyFlight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Raw occupation error on a single material flight -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans
open scoped Interval

variable {n : ℕ} {L p : ℝ} {P : Packing (Fin n) L L}
    {v : Point → ℝ} {s : ℝ} {F : TransverseFlow v s} {d : TransportDirection}
    {Q : Set Point} {bit : Point → ℝ} {a b l : ℝ}

/-- Error of a constant prediction on the portion inside the board. -/
def bitError (P : Packing (Fin n) L L) (d : TransportDirection) (p pred : ℝ) (z : Point) :=
  (rect L L).indicator (fun u => ENNReal.ofReal |high P d p u - pred|) z

theorem bit_error_le {pred : ℝ} (valid : pred ∈ Icc (0 : ℝ) 1) (z : Point) :
    bitError P d p pred z ≤ 1 := by
  by_cases inside : z ∈ rect L L
  · rw [bitError,indicator_of_mem inside,← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    unfold high highBit
    split <;> rw [abs_le] <;> constructor <;> linarith [valid.1,valid.2]
  rw [bitError,indicator_of_notMem inside]
  exact zero_le

/-- The parameter e is an allowance for a failed observation. At a
clean start it can be zero. At a bad start pay the initial flux. -/
theorem CleanBits.error_at (clean : CleanBits P d p Q bit)
    (hv : ContDiff ℝ 1 v) (slow : ∀ z, |v z| ≤ 1 / 2)
    {pred : ℝ} (valid : pred ∈ Icc (0 : ℝ) 1) {e : ℝ≥0∞}
    (start : ENNReal.ofReal (F.jacobian a l) ≤ e ∨
      (F.position a l, a) ∉ Q ∧ bit (F.position a l, a) = pred)
    {u : ℝ} (hu : u ∈ uIcc a b) :
    ENNReal.ofReal (F.jacobian a l) * bitError P d p pred (F.position u l, u) ≤
      visitRate F Q l u + (2 * visitCost F Q l a b + stepFlux F l a b + e) := by
  have le := mul_le_of_le_one_right' (a := ENNReal.ofReal (F.jacobian a l))
    (bit_error_le (P := P) (d := d) (p := p) valid (F.position u l, u))
  rcases start with paid|⟨ca,eq⟩
  · exact le.trans (paid.trans (le_add_left (le_add_left le_rfl)))
  by_cases long : ENNReal.ofReal (1 / 2) ≤ volume (visitsAt F Q l ∩ uIcc a b)
  · exact le.trans ((dirty_flight hv clean.measurable long).trans
      (le_add_left (le_add_right le_rfl)))
  by_cases bad : (F.position u l, u) ∈ Q
  · rw [visitRate,indicator_of_mem bad,mul_one]
    exact le.trans ((step_jacobian hv left_mem_uIcc hu).trans
      (add_le_add le_rfl (le_add_right (le_add_left le_rfl))))
  have hit := (clean.trajectory slow (lt_of_not_ge long) ca hu bad).trans eq
  by_cases inside : (F.position u l, u) ∈ rect L L
  · rw [bitError,indicator_of_mem inside,← clean.agree _ bad inside,hit,sub_self,abs_zero,
      ENNReal.ofReal_zero,mul_zero]
    exact zero_le
  rw [bitError,indicator_of_notMem inside,mul_zero]
  exact zero_le

def rawFlight (P : Packing (Fin n) L L) (d : TransportDirection) (p pred : ℝ)
    (F : TransverseFlow v s) (l a b : ℝ) :=
  ∫⁻ u in uIoc a b,
    ENNReal.ofReal (F.jacobian a l) * bitError P d p pred (F.position u l, u)

theorem CleanBits.flight_error (clean : CleanBits P d p Q bit)
    (hv : ContDiff ℝ 1 v) (slow : ∀ z, |v z| ≤ 1 / 2)
    {pred : ℝ} (valid : pred ∈ Icc (0 : ℝ) 1) {e : ℝ≥0∞}
    (start : ENNReal.ofReal (F.jacobian a l) ≤ e ∨
      (F.position a l, a) ∉ Q ∧ bit (F.position a l, a) = pred)
    {D : ℝ} (short : |b - a| ≤ D) :
    rawFlight P d p pred F l a b ≤ visitCost F Q l a b +
      ENNReal.ofReal D * (2 * visitCost F Q l a b + stepFlux F l a b + e) := by
  unfold rawFlight
  apply (setLIntegral_mono' measurableSet_uIoc (fun _ hu =>
    clean.error_at hv slow valid start (uIoc_subset_uIcc hu))).trans
  rw [lintegral_add_right _ measurable_const,setLIntegral_const,mul_comm _ (volume _)]
  refine add_le_add le_rfl (mul_le_mul_left ?_ _)
  rw [uIoc,Real.volume_Ioc,max_sub_min_eq_abs]
  exact ENNReal.ofReal_le_ofReal short

end SquarePacking.WastedSpace.SharpWaste.Gap
