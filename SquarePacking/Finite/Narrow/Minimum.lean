module

public import SquarePacking.Finite.Narrow.Layout
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # The unique minimizing slope of the alternating row -/

@[expose] public section
noncomputable section

namespace SquarePacking.Narrow

open Real Set Filter Topology

variable {k : ℕ} {W x : ℝ}

private theorem hyp_deriv (x : ℝ) : HasDerivAt hyp (x / hyp x) x := by
  have e := (((hasDerivAt_id' x).fun_pow 2).const_add 1).sqrt (by dsimp; positivity)
  convert e using 1
  · rfl
  norm_num [hyp]
  ring

/-- Derivative of the alternating height, with the radical written as
hyp x * (1 + 1/x). -/
def rate (k : ℕ) (W x : ℝ) : ℝ :=
  2 * alpha W + k * ((x + 1) / hyp x - hyp x / x ^ 2 - W / 2 * (1 - 1 / x ^ 2))

theorem height_deriv (k : ℕ) (W : ℝ) (p : 0 < x) :
    HasDerivAt (height k W) (rate k W x) x := by
  have d := hasDerivAt_id' x
  have i := (hasDerivAt_const x (1 : ℝ)).div d p.ne'
  have H := ((d.const_mul (2 * alpha W)).const_add 2).add
    ((((hyp_deriv x).mul (i.const_add 1)).sub ((d.add i).const_mul (W / 2))).const_mul (k : ℝ))
  have eq : height k W =ᶠ[𝓝 x] fun y =>
      2 + 2 * alpha W * y + k * (hyp y * (1 + 1 / y) - W / 2 * (y + 1 / y)) := by
    filter_upwards [lt_mem_nhds p] with y hy
    rw [height, step, step_root hy, span]
  apply HasDerivAt.congr_of_eventuallyEq _ eq
  convert H using 1
  simp only [rate, Pi.div_apply]
  have r := hyp_pos x
  field_simp
  ring

private def second (k : ℕ) (W x : ℝ) : ℝ :=
  k * (x ^ 2 * (1 + x) + 2 * hyp x ^ 2 - W * hyp x ^ 3) / (x ^ 3 * hyp x ^ 3)

private theorem rate_deriv (k : ℕ) (W : ℝ) (p : 0 < x) :
    HasDerivAt (rate k W) (second k W x) x := by
  have r := hyp_pos x
  have d := hasDerivAt_id' x
  have dd := d.fun_pow 2
  have i := (hasDerivAt_const x (1 : ℝ)).div dd (by dsimp; positivity)
  have a := (d.add_const 1).div (hyp_deriv x) r.ne'
  have b := (hyp_deriv x).div dd (by dsimp; positivity)
  have e := (((a.sub b).sub ((i.const_sub 1).const_mul (W / 2))).const_mul (k : ℝ)).const_add
    (2 * alpha W)
  convert e using 1
  · rfl
  norm_num [second]
  field_simp
  ring_nf
  rw [show hyp x ^ 4 = (1 + x ^ 2) ^ 2 by rw [← hyp_sq]; ring, hyp_sq]
  ring

private theorem second_pos (hk : 1 ≤ k) (hi : W ≤ 2) (p : 0 < x) (q : x ≤ 1) :
    0 < second k W x := by
  have r := hyp_pos x
  have e := hyp_sq x
  have rp : 1 < hyp x := by nlinarith
  have aux : 0 < (1 + x) * (1 + hyp x) - 2 * hyp x ^ 2 := by
    linarith only [e, mul_pos (show 0 < 1 + x by linarith) (sub_pos.mpr rp),
      mul_nonneg p.le (sub_nonneg.mpr q)]
  have pos : 0 < x ^ 2 * (1 + x) + 2 * hyp x ^ 2 - 2 * hyp x ^ 3 := by
    apply pos_of_mul_pos_left _ (show 0 ≤ 1 + hyp x by linarith)
    linarith only [mul_pos (sq_pos_of_pos p) aux,
      congrArg (fun z => hyp x ^ 2 * z) e]
  have hw : 0 < x ^ 2 * (1 + x) + 2 * hyp x ^ 2 - W * hyp x ^ 3 := by
    linarith [mul_le_mul_of_nonneg_right hi (pow_pos r 3).le]
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  exact div_pos (mul_pos kp hw) (by positivity)

theorem height_convex (hk : 1 ≤ k) (hi : W ≤ 2) :
    StrictConvexOn ℝ (Ioc 0 1) (height k W) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Ioc _ _)
    (fun x hx => (height_deriv k W hx.1).continuousAt.continuousWithinAt)
  intro x hx
  have e : deriv (height k W) =ᶠ[𝓝 x] rate k W := by
    filter_upwards [lt_mem_nhds hx.1] with y hy using (height_deriv k W hy).deriv
  change 0 < deriv (deriv (height k W)) x
  rw [((rate_deriv k W hx.1).congr_of_eventuallyEq e).deriv]
  exact second_pos hk hi hx.1 hx.2

private theorem rate_half (hk : 1 ≤ k) (hi : W < 2) : rate k W (1/2) < 0 := by
  have r := hyp_pos (1/2)
  have sq := hyp_sq (1/2)
  have b : hyp (1/2) < 7/6 := by nlinarith
  have neg : (1/2 + 1) / hyp (1/2) - hyp (1/2) / (1/2) ^ 2 -
      W / 2 * (1 - 1 / (1/2) ^ 2) < -3 * alpha W := by
    unfold alpha
    field_simp
    linarith
  have kp : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have pos : 0 < alpha W := by unfold alpha; linarith
  unfold rate
  linarith only [pos, mul_lt_mul_of_pos_left neg (show 0 < (k : ℝ) by linarith),
    mul_le_mul_of_nonneg_right kp pos.le]

theorem minimizing_slope (hk : 1 ≤ k) (hi : W < 2) :
    ∃! x : ℝ, x ∈ Ioo 0 1 ∧ IsMinOn (height k W) (Ioc 0 1) x := by
  have rr := hyp_pos 1
  have r : 2 / hyp 1 = hyp 1 := by
    rw [div_eq_iff rr.ne']
    nlinarith [hyp_sq 1]
  have pos : 0 < rate k W 1 := by
    norm_num [rate, r, alpha]
    linarith
  have c : ContinuousOn (rate k W) (Icc (1/2) 1) :=
    fun x hx => (rate_deriv k W (show 0 < x by linarith [hx.1])).continuousAt.continuousWithinAt
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc (by norm_num) c
    (show (0 : ℝ) ∈ Icc _ _ from ⟨(rate_half hk hi).le, pos.le⟩)
  have p : 0 < x := by linarith [hx.1]
  have q : x < 1 := hx.2.lt_of_ne (by rintro rfl; linarith)
  have conv := height_convex hk hi.le
  have h : IsMinOn (height k W) (Ioc 0 1) x := by
    apply conv.convexOn.isMinOn_of_rightDeriv_eq_zero
    · rw [interior_Ioc]
      exact ⟨p, q⟩
    exact ((height_deriv k W p).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x)).trans he
  exact ⟨x, ⟨⟨p, q⟩, h⟩, fun y hy => conv.eq_of_isMinOn hy.2 h
    ⟨hy.1.1, hy.1.2.le⟩ ⟨p, q.le⟩⟩

end SquarePacking.Narrow
