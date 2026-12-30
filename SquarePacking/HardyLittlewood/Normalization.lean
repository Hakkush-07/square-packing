module

public import SquarePacking.HardyLittlewood.Refinement
public import CenteredMaximal.Recursive.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Recover the full reciprocal density

For a period of cost P and area A, take q = 1 + nP and m = An(q + 1).
Then Pm = A(q² - 1), just short of the refined area. Lin's strict
periodic theorem applies on every such grid. The loss tends to zero.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.HardyLittlewood.Period

open CenteredMaximal CenteredMaximal.Recursive Filter
open scoped ENNReal Topology

variable {p : Period}

/-- Exact normalization keeps the budget strict and leaves at least one
unit of mass per fine cell of the recursive background. -/
private theorem budget {A P n : ℤ} (hp : 0 < P) (ha : P < A) (hn : 2 ≤ n) :
    let q := 1 + n * P
    let m := A * n * (q + 1)
    q ^ 2 ≤ m ∧ m * P < A * q ^ 2 := by
  intro q m
  have np : 2 ≤ n * P := hn.trans (le_mul_of_one_le_right (by omega) hp)
  have eq : m * P = A * (q ^ 2 - 1) := by unfold m q; ring
  have hs : P + 1 ≤ q ^ 2 := by
    have := le_mul_of_one_le_left hp.le (show 1 ≤ n by omega)
    have hq : P + 1 ≤ q := by unfold q; omega
    exact hq.trans (by nlinarith)
  refine ⟨(Int.mul_le_mul_right hp).mp ?_, by rw [eq]; linarith⟩
  rw [eq]
  have h := mul_le_mul_of_nonneg_right (show P + 1 ≤ A by omega) (sub_nonneg.mpr
    (show 1 ≤ q ^ 2 by omega))
  linarith

private theorem fine_bound (c : p.Checked) (hp : 0 < p.price) (ha : p.price < p.area)
    (n : ℤ) (hn : 2 ≤ n) :
    let q := 1 + n * p.price
    ENNReal.ofReal (((p.k * p.area * (q - 2) : ℤ) : ℝ) / (p.d * p.price * (q + 1) : ℤ)) ≤
      weakTypeConstant 2 := by
  intro q
  let m := p.area * n * (q + 1)
  let k := p.k * p.area * (q - 2)
  let d := p.d * p.price * (q + 1)
  have ap := hp.trans ha
  have qp : 2 < q := by
    have := hn.trans (le_mul_of_one_le_right (by omega) hp)
    unfold q
    omega
  have hq : 0 < q := by omega
  have hk : 0 < k := mul_pos (mul_pos c.num ap) (by omega)
  have hd : 0 < d := mul_pos (mul_pos c.den hp) (by omega)
  obtain ⟨hm, cost⟩ := budget hp ha hn
  have gap : k * (q + 1) ^ 2 * p.d < d * m * p.k := by
    have eq : d * m * p.k - k * (q + 1) ^ 2 * p.d = p.d * p.k * p.area * (q + 1) ^ 2 := by
      unfold k d m q
      ring
    exact sub_pos.mp (eq ▸ (by
      have := c.den
      have := c.num
      positivity : 0 < p.d * p.k * p.area * (q + 1) ^ 2))
  have val := refined_valid c hq hm
  have hw := mul_pos hq c.width
  have hh := mul_pos hq c.height
  have price : CenteredMaximal.Recursive.cost (p.refineGrid q m) < q * p.w * (q * p.h) := by
    rw [refined_cost, show q * p.w * (q * p.h) = p.area * q ^ 2 by unfold area; ring]
    exact cost
  exact periodic_bound hw hh val price
    (div_pos (Int.cast_pos.mpr hk) (Int.cast_pos.mpr hd))
    (lift_win _ _ k d _ hw hh hd val (refined_hit c hq hm hk hd gap))

/-- The periodic certificate proves the threshold divided by the actual
mean density. No strict surplus in the individual rectangle tests is needed. -/
theorem normalized (c : p.Checked) (hp : 0 < p.price) (ha : p.price < p.area) :
    ENNReal.ofReal ((p.k : ℝ) * p.area / (p.d * (p.price : ℝ))) ≤ weakTypeConstant 2 := by
  let v := (p.k : ℝ) * p.area / (p.d * (p.price : ℝ))
  have pp : 0 < (p.price : ℝ) := by exact_mod_cast hp
  have pd : 0 < (p.d : ℝ) := by exact_mod_cast c.den
  have grow : Tendsto (fun n : ℕ ↦ 2 + (n : ℝ) * p.price) atTop atTop :=
    tendsto_atTop_add_const_left _ 2 (tendsto_natCast_atTop_atTop.atTop_mul_const pp)
  have lim : Tendsto (fun n : ℕ ↦ v * (1 - 3 / (2 + (n : ℝ) * p.price))) atTop (𝓝 v) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop grow) |>.const_mul v
  apply le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp lim)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have e := fine_bound c hp ha n (by exact_mod_cast hn)
  dsimp only [Function.comp_apply, v]
  dsimp only at e
  push_cast at e
  convert e using 2
  have hn' : 0 < 2 + (n : ℝ) * p.price := by positivity
  rw [show 1 + (n : ℝ) * p.price + 1 = 2 + (n : ℝ) * p.price by ring]
  field_simp
  ring

end SquarePacking.HardyLittlewood.Period
