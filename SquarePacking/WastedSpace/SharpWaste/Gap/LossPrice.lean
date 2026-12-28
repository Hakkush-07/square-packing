module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ReservedCharge
public import SquarePacking.WastedSpace.SharpWaste.Spans.Application
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Converting the reserved area to a deficit in the six charges
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging

variable {m ε t h u k N c s E W V M : ℝ}

private theorem real_price (pm : 0 < m) (ne : 0 ≤ ε) (pt : 0 < t) (nh : 0 ≤ h)
    (loss : t + h ≤ min u 1) (nk : 0 ≤ k) (pn : 0 < N) (nc : 0 ≤ c)
    (pe : 0 < E) (hm : 1 ≤ M) (hv : 0 ≤ V) (le : V ≤ W) (low : W / E ≤ M)
    (err : max (multiplier m ε u - 2) 0 * M + 25 * c * (k / N) ≤ s) :
    2 * ((1 + ε) / m) ≤ 2 + s ∧
    (1 + ε) / m * ((2 + t) * (W - V) + h * W) + 25 * k * (c * E) / N + V ≤
      (2 * (W / E) + s) * E := by
  let j := (1 + ε) / m
  let a := max (multiplier m ε u - 2) 0
  have nj : 0 ≤ j := by unfold j; positivity
  have na : 0 ≤ a := le_max_right ..
  have lu := loss.trans (min_le_left ..)
  have ls := loss.trans (min_le_right ..)
  have capped : j * (2 + (t + h)) ≤ 2 + a := by
    apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl lu) nj).trans
    exact sub_le_iff_le_add'.mp (le_max_left ..)
  have mu : a * M ≤ s := le_trans
    (le_add_of_nonneg_right (by positivity : 0 ≤ 25 * c * (k / N))) err
  constructor
  · change 2 * j ≤ _
    linarith only [capped,(le_mul_of_one_le_right na hm).trans mu,
      mul_nonneg nj (show 0 ≤ t + h by positivity)]
  have bill : j * ((2 + t) * (W - V) + h * W) ≤ (2 + a) * (W - V / 2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right capped (show 0 ≤ W - V/2 by linarith))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ nj
    linarith only [mul_le_mul_of_nonneg_right ls hv,hv,mul_nonneg pt.le hv]
  have ex : a * (W / E) + 25 * c * (k / N) ≤ s :=
    (add_le_add (mul_le_mul_of_nonneg_left low na) le_rfl).trans err
  have scaled : a * W + 25 * k * (c * E) / N ≤ s * E := by
    apply le_trans _ (mul_le_mul_of_nonneg_right ex pe.le)
    exact le_of_eq (by field_simp)
  rw [add_mul (2 * _),mul_assoc 2 (W / E) E,div_mul_cancel₀ _ pe.ne']
  change j * _ + _ + _ ≤ _
  linarith only [bill,scaled,mul_nonneg na hv]

/-- The part of the estimate used to absorb a local charge has no
dependence on the chosen time measures or the number of boxes. -/
theorem loss_price (pm : 0 < m) (ne : 0 ≤ ε) (pt : 0 < t) (nh : 0 ≤ h)
    (loss : t + h ≤ min u 1) (nk : 0 ≤ k) (pn : 0 < N) (nc : 0 ≤ c)
    (pe : 0 < E) (hm : 1 ≤ M) (hv : 0 ≤ V) (le : V ≤ W) (low : W / E ≤ M)
    (err : max (multiplier m ε u - 2) 0 * M + 25 * c * (k / N) ≤ s)
    {T J L F : ℝ≥0∞}
    (test : F ≤ ENNReal.ofReal ((1 + ε) / m) * T + J)
    (total : T ≤ ENNReal.ofReal ((2 + t) * (W - V)) + ENNReal.ofReal (h * W) + 2 * L)
    (ends : J ≤ ENNReal.ofReal (25 * k * (c * E) / N)) :
    F + ENNReal.ofReal V ≤ ENNReal.ofReal ((2 * (W / E) + s) * E) +
      ENNReal.ofReal (2 + s) * L := by
  obtain ⟨bound,price⟩ := real_price pm ne pt nh loss nk pn nc pe hm hv le low err
  have pos := sub_nonneg.mpr le
  have nw := hv.trans le
  have nr : 0 ≤ (1 + ε) / m := by positivity
  apply (add_le_add (test.trans (add_le_add (mul_le_mul_right total _) ends)) le_rfl).trans
  rw [mul_add,add_right_comm _ (_ * (2 * L)),add_right_comm _ (_ * (2 * L)),
    ← mul_assoc _ 2 L,mul_comm _ 2,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul nr,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) hv]
  apply add_le_add (ENNReal.ofReal_le_ofReal price)
  apply mul_le_mul_left
  simpa using (ENNReal.ofReal_le_ofReal bound)

end SquarePacking.WastedSpace.SharpWaste.Gap
