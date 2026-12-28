module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Clocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The physical step and the high inclination
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

open Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L δ x p r B q σ ε a w ζ m : ℝ} {P : Packing (Fin n) L L}
    {positive : Bool}

private theorem period_upper (pa : 0 < a) (px : 0 < x) (pp : 0 < p)
    (pw : 0 < w) (se : σ ≤ 1) (ns : 0 ≤ σ)
    (cl : |p * x ^ 6 - √(2 * a)| ≤ σ)
    (small : σ * (2 * √(2 * a) + 1) ≤ 2 * a * ζ)
    (period : w * (a / x ^ 12) = ζ) :
    (1 - cos p) * w ≤ ζ * (1 + ζ) := by
  have rate := pow_le_pow_left₀ (by positivity : 0 ≤ p * x ^ 6)
    (show p * x ^ 6 ≤ √(2 * a) + σ by linarith only [(abs_le.mp cl).2]) 2
  have coef : 1 - cos p ≤ (1 + ζ) * (a / x ^ 12) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [rate,small,sq_sqrt (by positivity : 0 ≤ 2 * a),
      mul_le_of_le_one_right ns se,mul_le_mul_of_nonneg_right (one_sub_sq_div_two_le_cos (x := p))
        (pow_nonneg px.le 12)]
  exact (mul_le_mul_of_nonneg_right coef pw.le).trans_eq
    (by rw [mul_assoc,mul_comm (a / x ^ 12),period,mul_comm])

private theorem height_lower (pm : 0 < m) (pa : 0 < a) (px : 0 < x) (pz : 0 < ζ)
    (lo : √(2 * a) / 2 ≤ p * x ^ 6) (sq : q ≤ √(2 * a) / 8)
    (big : 8 * (m * a) / (ζ * √(2 * a)) ≤ x) :
    2 * x ^ 5 ≤ ζ * ((p - 2 * (q * (1 / x ^ 6))) * (x ^ 12 / (m * a))) := by
  have rate : 2 * (m * a) ≤ ζ * (p * x ^ 6 - 2 * q) * x := by
    have key : √(2 * a) / 4 ≤ p * x ^ 6 - 2 * q := by linarith only [lo,sq]
    linarith only [(div_le_iff₀ (by positivity)).mp big,
      mul_le_mul_of_nonneg_right key (mul_nonneg pz.le px.le)]
  field_simp
  linarith only [rate]

/-- Uniform scale assumptions for the transverse test, derived from
the same balanced budget as the original clock. -/
theorem ClockBoard.return_angles (hu : r < 1) (pm : 0 < m) (pz : 0 < ζ)
    (hl : 1 ≤ L) (eq : x = rootScale L) (hx : 2 ≤ x)
    (board : ClockBoard P δ p x (optimizer r) r q B σ ε positive)
    (se : σ ≤ 1) (sq : q ≤ √(2 * optimizer r) / 8)
    (small : σ * (2 * √(2 * optimizer r) + 1) ≤ 2 * optimizer r * ζ)
    (big : 8 * √(2 * optimizer r) ≤ x)
    (wide : 4 * optimizer r / (√(2 * optimizer r) / 2) ≤ x)
    (low : 2 * optimizer r / q ≤ x) (pq : 0 < q)
    (tall : 8 * (m * optimizer r) / (ζ * √(2 * optimizer r)) ≤ x)
    (period : (x ^ 12 / (m * optimizer r)) * (optimizer r / x ^ 12) = ζ) :
    let a := optimizer r
    let w := x ^ 12 / (m * a)
    let t := 2 * a / x ^ 12
    0 ≤ t ∧ t ≤ q * (1 / x ^ 6) ∧ SingleHigh P.pinwheelCompletion δ t p ∧
      4 * p ≤ 1 / x ^ 2 ∧ (1 - cos p) * w ≤ ζ * (1 + ζ) ∧
      2 * x ^ 5 ≤ ζ * ((p - 2 * (q * (1 / x ^ 6))) * w) := by
  intro a w t
  have pa : 0 < a := optimizer_pos hu
  have px : 0 < x := by linarith
  have hx' : 1 ≤ x := by linarith
  have wx : L ^ (1 / 5 : ℝ) = x ^ 6 := by
    rw [eq,rootScale,← Real.rpow_mul_natCast (zero_le_one.trans hl)]
    norm_num
  obtain ⟨hg,high,⟨e,pe,c,_,u,v,z,_,_,bundle⟩,_⟩ := board
  have cut : 1 / x ^ 2 ≤ δ := by rw [eq]; exact (cap_from_bundle bundle).1
  have radius : 2 * √(2 * a) ≤ x := by
    change 8 * √(2 * a) ≤ x at big
    linarith [sqrt_nonneg (2 * a)]
  obtain ⟨pp,nt,_,_,single⟩ := clock_angles pa hx' radius wide wx cut hg high
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,bal,_⟩ := bundle
  have cl : |p * x ^ 6 - √(2 * a)| ≤ σ := bal.1.le.trans pe.2
  refine ⟨nt,?_,single,?_,period_upper pa px pp (by unfold w; positivity) se
    (pe.1.le.trans pe.2) cl small period,height_lower pm pa px pz hg.1 sq tall⟩
  · have key := (div_le_iff₀' pq).mp (low.trans (le_self_pow₀ hx' (by decide : 6 ≠ 0)))
    unfold t
    field_simp
    linarith only [key]
  have key : 4 * p * x ^ 6 ≤ x ^ 4 := by
    change 8 * √(2 * a) ≤ x at big
    have up : p * x ^ 6 ≤ 2 * √(2 * a) := hg.2
    linarith only [up,big,le_self_pow₀ hx' (by decide : 4 ≠ 0)]
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (by positivity : 0 < x ^ 4)
  linarith only [key]

end SquarePacking.WastedSpace.SharpWaste.Gap
