module

public import SquarePacking.WastedSpace.Transition.ClearMean
import Mathlib.Tactic.Linarith

/-! # Clearance for the interpolated angular profiles -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste Charging

variable {ι : Type} {tile : ι → UnitSquare} {δ μ t s : ℝ}
    {Q : Tube tile δ} {R : Work}

/-- The section under consideration can be inside an interpolation
interval. Control its two real endpoint averages instead. -/
theorem patched_clear (S : Finset ℝ)
    (low : ∀ u, |u - t| ≤ 1 → |Q.mean u| ≤ μ) (near : |s - t| ≤ 1 / 2) :
    |patched S Q.discrepancy s - (|Q.slope|)| ≤ μ := by
  have point (u : ℝ) (hu : |u - t| ≤ 1) : |Q.discrepancy u - (|Q.slope|)| ≤ μ := by
    rw [Tube.discrepancy, ← abs_neg Q.slope]
    apply (abs_abs_sub_abs_le ..).trans
    rw [sub_neg_eq_add,sub_add_cancel]
    exact low u hu
  unfold patched
  split
  case isFalse => exact point _ (by linarith)
  case isTrue h =>
    let a := h.choose - 1 / 8
    let b := h.choose + 1 / 8
    have sa : a ≤ s := h.choose_spec.2.1
    have sb : s ≤ b := h.choose_spec.2.2
    have d : b - a = 1 / 4 := by unfold a b; ring
    have l := abs_le.mp (point a (abs_le.mpr (by constructor <;> linarith [abs_le.mp near])))
    have r := abs_le.mp (point b (abs_le.mpr (by constructor <;> linarith [abs_le.mp near])))
    let q := (s - a) / (b - a)
    have nq : 0 ≤ q := div_nonneg (by linarith) (by linarith)
    have up : q ≤ 1 := (div_le_one (by linarith : 0 < b - a)).mpr (by linarith)
    have w := sub_nonneg.mpr up
    change |(1 - q) * Q.discrepancy a + q * Q.discrepancy b - (|Q.slope|)| ≤ μ
    rw [abs_le]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left l.1 w,mul_le_mul_of_nonneg_left r.1 nq]
    linarith only [mul_le_mul_of_nonneg_left l.2 w,mul_le_mul_of_nonneg_left r.2 nq]

def tailProfile (Q : Tube tile δ) :=
  (Q.slope = 0 ∧ Q.transform = id) ∨
    ∃ K : ℝ, Q.transform = compareAt K Q.slope (Q.floor / Q.M)

theorem trimmed_zero (nm : 0 ≤ μ) (basic : Q.Basic) (shape : tailProfile Q)
    (low : ∀ u, |u - t| ≤ 1 → |Q.mean u| ≤ μ) (near : |s - t| ≤ 1 / 2) :
    (trim Q false μ).value R s = 0 := by
  have b := abs_le.mp (patched_clear R.centers low near)
  have h : Q.value R s ≤ μ := by
    rcases shape with ⟨flat,form⟩ | ⟨K,form⟩
    · change Q.transform (Q.clipped R s) ≤ μ
      rw [form,id_eq,Tube.clipped,cut]
      rw [flat,abs_zero] at b
      exact max_le (by linarith [div_nonneg basic.floor basic.weight.pos.le]) nm
    rw [Tube.value_comparison form,comparison]
    exact min_le_of_right_le (max_le (by
      linarith [le_max_left (patched R.centers Q.discrepancy s - Q.floor / Q.M) 0]) nm)
  rw [trim_value,ite_eq_right (by decide),cut,max_eq_right (sub_nonpos.mpr h)]

end SquarePacking.WastedSpace.Transition
