module

public import SquarePacking.WastedSpace.Transition.LineMasks
public import SquarePacking.WastedSpace.Transition.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Critical scales for unwrapped sections -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open Filter

/- Write x = k^(1/15). Then the cutoff is x⁻⁵, the mask width x¹⁰
and the waste scale x⁹. All width and energy losses are O(x¹⁴). -/
theorem mask_width_cost {M x W : ℝ} (hm : 1 ≤ M) (hx : 1 ≤ x)
    (hn : 0 ≤ W) (hw : W ≤ 3 * M * x ^ 9) :
    let t := 1 / x ^ 5
    W / t + t * W ^ 2 ≤ (3 * M + (3 * M) ^ 2) * x ^ 14 := by
  intro t
  have pm := zero_lt_one.trans_le hm
  have px := zero_lt_one.trans_le hx
  have pt : 0 < t := by unfold t; positivity
  have a : W / t ≤ 3 * M * x ^ 14 := by
    rw [div_le_iff₀ pt, show 3 * M * x ^ 14 * t = 3 * M * x ^ 9 by
      unfold t; field_simp]
    exact hw
  have b : t * W ^ 2 ≤ (3 * M) ^ 2 * x ^ 14 := by
    rw [show t = 1 / x ^ 5 from rfl, one_div, inv_mul_le_iff₀ (by positivity : 0 < x ^ 5)]
    apply (pow_le_pow_left₀ hn hw 2).trans
    rw [mul_pow, ← pow_mul, mul_left_comm, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) (by positivity)
  rw [add_mul]
  exact add_le_add a b

private theorem costs {M C D F : ℝ} (hm : 1 ≤ M) (hc : 0 < C) (hd : 0 < D) (hf : 0 < F) :
    ∃ K > (0 : ℝ), ∀ {x W : ℝ}, 1 ≤ x → 0 ≤ W → W ≤ 3 * M * x ^ 9 →
    let t := 1 / x ^ 5
    let B := C * (W / t + t * W ^ 2)
    let V := D * (2 * x ^ 10) * t * W
    8 * (B + V) ≤ K * x ^ 14 ∧ 2 * (4 * B + F * t * W) ≤ K * x ^ 14 := by
  have pm := zero_lt_one.trans_le hm
  refine ⟨8 * (C * (3 * M + (3 * M) ^ 2) + D * 2 * (3 * M)) + 2 * F * (3 * M),
    by positivity, ?_⟩
  intro x W hx hn hw t B V
  have px := zero_lt_one.trans_le hx
  have pt : 0 < t := by unfold t; positivity
  have v : V ≤ D * 2 * (3 * M) * x ^ 14 := by
    apply (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ D * (2 * x ^ 10) * t)).trans
    unfold t
    field_simp
    exact le_rfl
  have e : F * t * W ≤ F * (3 * M) * x ^ 14 := by
    apply (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ F * t)).trans
    rw [show F * t * (3 * M * x ^ 9) = F * (3 * M) * x ^ 4 by unfold t; field_simp]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) (by positivity)
  have d := mul_le_mul_of_nonneg_left (mask_width_cost hm hx hn hw) hc.le
  have z : 0 ≤ D * 2 * (3 * M) * x ^ 14 := by positivity
  have y : 0 ≤ F * (3 * M) * x ^ 14 := by positivity
  unfold B t
  constructor <;> linarith only [d,e,v,z,y]

/-- These are the mass and energy requirements of the mixed bound, on
every packing of bounded scaled waste. They work for every choice of
clearance parameters obeying the displayed scalar restriction. -/
theorem small_masks {M σ : ℝ} (hm : 1 ≤ M) (ps : 0 < σ) :
    ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} {r : ℝ}, 0 ≤ r → r ≤ 1 / 4 →
    k * r ≤ M * (k : ℝ) ^ (3 / 5 : ℝ) →
    ∀ P : Packing (Fin n) (k + r) (k + r), P.waste ≤ 3 * M * (k : ℝ) ^ (3 / 5 : ℝ) →
    let x := (k : ℝ) ^ (1 / 15 : ℝ)
    let t := 1 / x ^ 5
    let w := x ^ 10
    ∃ s < (0 : ℝ), ∃ u < (0 : ℝ),
    let J := profile P .horizontal t s
    let K := profile P .vertical t u
    ∀ {μ R : ℝ}, r * (R + 6) ^ 2 ≤ σ * μ →
    Small P ((k : ℝ) ^ (3 / 5 : ℝ)) σ w⁻¹ t μ R (fraction P .horizontal) (fraction P .vertical)
      (mask J w) (mask K w) := by
  obtain ⟨C,D,F,δ,hc,hd,hf,hδ,make⟩ := line_masks
  obtain ⟨A,ha,bound⟩ := costs hm hc hd hf
  have growth := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 15)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, growth.eventually (eventually_ge_atTop (M / σ)),
    growth.eventually (eventually_ge_atTop (A / σ)),
    growth.eventually (eventually_ge_atTop (1 / δ))] with k hk sm sa sd
  intro n r hr hu size P waste x t w
  let L := (k : ℝ) + r
  have nk : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have kp := zero_lt_one.trans_le nk
  have pl : 0 < L := by unfold L; positivity
  have hx : 1 ≤ x := Real.one_le_rpow nk (by norm_num)
  have px := zero_lt_one.trans_le hx
  have h15 : x ^ 15 = (k : ℝ) := by
    unfold x
    rw [← Real.rpow_mul_natCast kp.le]; norm_num
  have h9 : x ^ 9 = (k : ℝ) ^ (3 / 5 : ℝ) := by
    unfold x
    rw [← Real.rpow_mul_natCast kp.le]; norm_num
  have hM : M ≤ σ * x := (div_le_iff₀' ps).mp sm
  have hA : A ≤ σ * x := (div_le_iff₀' ps).mp sa
  have pt : 0 < t := by unfold t; positivity
  have tw : 1 ≤ w := one_le_pow₀ hx
  have dt : t ≤ δ := (div_le_iff₀ (by positivity : 0 < x ^ 5)).mpr
    ((div_le_iff₀' hδ).mp ((show 1 / δ ≤ x from sd).trans (le_self_pow₀ hx (by decide))))
  obtain ⟨s,hs,u,us,rows,cols,energy⟩ := make hr hu pt dt tw P
  refine ⟨s,hs,u,us,?_⟩
  intro J K μ R clear
  rw [← h9] at waste size
  have losses := bound hx (P.waste_nonneg pl.le pl.le) waste
  have upper : A * x ^ 14 ≤ σ * k := by
    rw [← h15]
    linarith only [mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ x ^ 14)]
  refine ⟨?_,?_,clear,?_,energy.trans (losses.2.trans upper)⟩
  · rw [← h9, inv_mul_le_iff₀ (by unfold w; positivity : 0 < w)]
    unfold w
    linarith only [mul_le_mul_of_nonneg_right (hm.trans hM) (by positivity : 0 ≤ x ^ 9)]
  · unfold t
    rw [mul_one_div, le_div_iff₀ (by positivity : 0 < x ^ 5)]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < x ^ 10)
    rw [← h15] at size
    linarith only [size,mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ x ^ 9)]
  · have first (d : TransportDirection) : (k : ℝ) * (1 - fraction P d) ≤
        volume.real (lowLines P d) := by
      obtain ⟨h,b⟩ := fraction_bounds P d pl
      exact (mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ L from le_add_of_nonneg_right hr)
        (sub_nonneg.mpr h.2)).trans b.le
    have mass := losses.1.trans upper
    change volume.real (lowLines P .horizontal) ≤ (∫ y in Icc 0 L, mask J w y) + _ at rows
    change volume.real (lowLines P .vertical) ≤ (∫ y in Icc 0 L, mask K w y) + _ at cols
    dsimp only [t,w,L] at *
    linarith only [first .horizontal, first .vertical, rows, cols, mass]

end SquarePacking.WastedSpace.Transition
