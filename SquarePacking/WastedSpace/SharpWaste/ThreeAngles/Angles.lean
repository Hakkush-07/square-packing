module

public import SquarePacking.WastedSpace.SharpWaste.ThreeAngles.RawError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One large angle in the completed packing
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.ThreeAngles

open Spans

/-- All other inclinations are at most H L^(-2/5). The large inclination
is d L^(-1/5), and d is allowed to vary with the packing. -/
def HighAt {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (H d : ℝ) :=
  let v := L ^ (1 / 5 : ℝ)
  ∀ i, (P.tile i).inclination * v ^ 2 ≤ H ∨ (P.tile i).inclination * v = d

theorem single_high {l h H t x δ d : ℝ} {n : ℕ}
    {P : Packing (Fin n) (x ^ 30) (x ^ 30)}
    (pt : 0 < t) (small : t ≤ l) (hx : 1 ≤ x) (cap : h ≤ x)
    (size : H / t ≤ x) (cut : 1 / x ^ 2 ≤ δ)
    (hd : d ∈ Icc l h) (angles : HighAt P H d) :
    SingleHigh P.pinwheelCompletion δ (t * (1 / x ^ 6)) (d * (1 / x ^ 6)) := by
  have px := zero_lt_one.trans_le hx
  have ds := small.trans hd.1
  have u : d * (1 / x ^ 6) ≤ 1 / x ^ 2 := by
    have h' : d ≤ x ^ 4 := hd.2.trans (cap.trans (le_self_pow₀ hx (by decide)))
    field_simp
    exact h'
  have v : H ≤ t * x ^ 6 :=
    (div_le_iff₀' pt).mp (size.trans (le_self_pow₀ hx (by decide)))
  have eq : (x ^ 30) ^ (1 / 5 : ℝ) = x ^ 6 := by
    rw [← Real.rpow_natCast_mul px.le, show (↑(30 : ℕ) : ℝ) * (1 / 5) = 6 by norm_num]
    norm_num
  refine ⟨u.trans cut,mul_le_mul_of_nonneg_right ds (by positivity),?_⟩
  rintro (i|i)
  · have angle := angles i
    rw [eq] at angle
    change (P.tile i).inclination ≤ _ ∨ (P.tile i).inclination = _
    rcases angle with a|a
    · left
      have b := a.trans v
      rw [sq,← mul_assoc] at b
      rw [← div_eq_mul_one_div]
      exact (le_div_iff₀ (by positivity)).mpr
        (le_of_mul_le_mul_right b (by positivity : 0 < x ^ 6))
    right
    rw [← div_eq_mul_one_div]
    exact (eq_div_iff (by positivity)).mpr a
  left
  rw [show (P.pinwheelCompletion (.inr i)).inclination = 0 from
    gridSquare_inclination (i.1.gridIndex i.2)]
  positivity

end SquarePacking.WastedSpace.SharpWaste.ThreeAngles
