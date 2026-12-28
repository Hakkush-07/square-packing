module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Balance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Equality in the two tests for each direction

Normalize the low charge by 2a, the two high charges by 2a/3 and
the large inclination by √(2a). In these units the product b³tn
is at least one. The supporting line for log at one gives the
arithmetic–geometric mean inequality with its equality case.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.ThreeAngles

open Spans Real FourAngles

/-- A finite test with no denominator involving the low charge.
B and N use the sampled direction, T uses the other direction. -/
def Direction (r ε d B T N : ℝ) :=
  let A := B / 2 + ε
  8 * (1-r) * d ≤ A ^ 2 * T + 2 * d * tolerance ε ∧
  16 * (1-r) ≤ A * d * N + 4 * tolerance ε

theorem normalized_test {b t n s : ℝ}
    (hb : 0 ≤ b) (ht : 0 ≤ t) (hn : 0 ≤ n) (hs : 0 < s)
    (peak : s ≤ b ^ 2 * t) (jump : 1 ≤ b * s * n) :
    5 ≤ 3 * b + t + n ∧ (3 * b + t + n ≤ 5 → b = 1 ∧ t = 1 ∧ n = 1 ∧ s = 1) := by
  have pb := hb.lt_of_ne (by rintro h; rw [← h] at jump; norm_num at jump)
  have pt := ht.lt_of_ne (by rintro h; rw [← h, mul_zero] at peak; linarith)
  have pn := hn.lt_of_ne (by rintro h; rw [← h, mul_zero] at jump; norm_num at jump)
  have l := Real.log_le_log hs peak
  have r := Real.log_le_log zero_lt_one jump
  rw [Real.log_mul (by positivity) pt.ne', Real.log_pow] at l
  rw [Real.log_one, Real.log_mul (by positivity) pn.ne', Real.log_mul pb.ne' hs.ne'] at r
  norm_num at l
  have a := Real.log_le_sub_one_of_pos pb
  have d := Real.log_le_sub_one_of_pos pt
  have e := Real.log_le_sub_one_of_pos pn
  refine ⟨by linarith, fun k => ?_⟩
  have B : b = 1 := by by_contra h; linarith [Real.log_lt_sub_one_of_pos pb h]
  have T : t = 1 := by by_contra h; linarith [Real.log_lt_sub_one_of_pos pt h]
  have N : n = 1 := by by_contra h; linarith [Real.log_lt_sub_one_of_pos pn h]
  rw [B, T] at peak
  rw [B, N] at jump
  exact ⟨B, T, N, by linarith⟩

theorem both_tests {bv bh th tv nv nh s : ℝ}
    (bs : 0 ≤ bv) (bt : 0 ≤ bh) (hs : 0 < s)
    (tp : 0 ≤ th) (np : 0 ≤ nv) (tq : 0 ≤ tv) (nq : 0 ≤ nh)
    (peakv : s ≤ bv ^ 2 * th) (jumpv : 1 ≤ bv * s * nv)
    (peakh : s ≤ bh ^ 2 * tv) (jumph : 1 ≤ bh * s * nh)
    (sharp : 3 * bv + 3 * bh + th + tv + nv + nh ≤ 10) :
    bv = 1 ∧ bh = 1 ∧ th = 1 ∧ tv = 1 ∧ nv = 1 ∧ nh = 1 ∧ s = 1 := by
  obtain ⟨v, w⟩ := normalized_test bs tp np hs peakv jumpv
  obtain ⟨x, y⟩ := normalized_test bt tq nq hs peakh jumph
  obtain ⟨b1, t1, n1, u⟩ := w (by linarith)
  obtain ⟨b2, t2, n2, _⟩ := y (by linarith)
  exact ⟨b1, b2, t1, t2, n1, n2, u⟩

/-- The product in the return inequality is exact at the optimizer. -/
theorem optimal_return {r : ℝ} (hr : r < 1) :
    let a := optimizer r
    16 * (1 - r) = a * (2 * a / 3) * √(2 * a) := by
  intro a
  have pa : 0 < a := optimizer_pos hr
  have u : (√a)^5 = 12*√2 * (1 - r) := root_fifth hr
  have h : (√a) ^ 2 = a := sq_sqrt pa.le
  rw [Real.sqrt_mul (by norm_num)]
  have v : (√a)^5 = a * a*√a := by
    rw [show (√a)^5 = (√a) ^ 2 * (√a) ^ 2*√a by ring, h]
  rw [v] at u
  linarith only [congrArg (fun z : ℝ => z * √2) u,
    congrArg (fun z : ℝ => z * (1 - r)) (sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))]

/-- At the end of the limit, assume the two separate tests in the units
of SharpWaste, once for a column and once for a row. -/
theorem coefficients {r σ Bv Bh Th Tv Nv Nh : ℝ}
    (hr : r < 1) (pos : 0 < σ)
    (bv : 0 ≤ Bv) (bh : 0 ≤ Bh) (th : 0 ≤ Th)
    (tv : 0 ≤ Tv) (nv : 0 ≤ Nv) (nh : 0 ≤ Nh)
    (pv : 8 * (1 - r) * σ ≤ (Bv / 2) ^ 2 * Th)
    (ph : 8 * (1 - r) * σ ≤ (Bh / 2) ^ 2 * Tv)
    (jv : 16 * (1 - r) ≤ Bv / 2 * σ * Nv)
    (jh : 16 * (1 - r) ≤ Bh / 2 * σ * Nh)
    (total : Bv + Bh + Th + Tv + Nv + Nh ≤ 2 * coefficientAt r) :
    let a := optimizer r
    Bv = 2 * a ∧ Bh = 2 * a ∧ Th = 2 * a / 3 ∧ Tv = 2 * a / 3 ∧
    Nv = 2 * a / 3 ∧ Nh = 2 * a / 3 ∧ σ = √(2 * a) := by
  intro a
  have pa : 0 < a := optimizer_pos hr
  let k := 2 * a / 3
  let s := √(2 * a)
  have pk : 0 < k := by unfold k; positivity
  have ps : 0 < s := by unfold s; positivity
  have ss : s ^ 2 = 2 * a := sq_sqrt (by positivity)
  have eq : 16 * (1 - r) = a * k * s := optimal_return hr
  have de : 8 * (1 - r) * s = a ^ 2 * k := by
    linarith only [congrArg (fun z : ℝ => z * s) eq, congrArg (fun z : ℝ => z * a * k) ss]
  have peak {B T : ℝ} (l : 8 * (1 - r) * σ ≤ (B / 2) ^ 2 * T) :
      σ / s ≤ (B / (2 * a)) ^ 2 * (T / k) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right l ps.le, congrArg (fun z : ℝ => z * σ) de]
  have jump {B N : ℝ} (l : 16 * (1 - r) ≤ B / 2 * σ * N) :
      1 ≤ B / (2 * a) * (σ / s) * (N / k) := by
    field_simp
    linarith only [eq, l]
  have sum : 3 * (Bv / (2 * a)) + 3 * (Bh / (2 * a)) + Th / k + Tv / k + Nv / k + Nh / k ≤ 10 := by
    change Bv + Bh + Th + Tv + Nv + Nh ≤ 2 * (10 / 3 * a) at total
    unfold k
    field_simp
    linarith only [total]
  obtain ⟨v, h, t, t', n, n', z⟩ := both_tests (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (peak pv) (jump jv) (peak ph) (jump jh) sum
  exact ⟨(div_eq_one_iff_eq (by positivity)).mp v, (div_eq_one_iff_eq (by positivity)).mp h,
    (div_eq_one_iff_eq pk.ne').mp t, (div_eq_one_iff_eq pk.ne').mp t',
    (div_eq_one_iff_eq pk.ne').mp n, (div_eq_one_iff_eq pk.ne').mp n',
    (div_eq_one_iff_eq ps.ne').mp z⟩

end SquarePacking.WastedSpace.SharpWaste.ThreeAngles
