module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The common denominator of the powers of k

One step in the exponent is 1/96. In particular waste has exponent
36, inverse strip height has exponent −20 and the path budget has
exponent −60. All orders below are ordinary big O at infinity. -/

@[expose] public section
noncomputable section

namespace SquarePacking.Deficiency.OrderedCover

open Filter

open Asymptotics

def power (i : ℤ) (k : ℕ) : ℝ := (k : ℝ) ^ ((i : ℝ) / 96)

theorem power_pos (i : ℤ) {k : ℕ} (hk : 0 < k) : 0 < power i k := by
  unfold power
  positivity

@[simp] theorem power_zero (k : ℕ) : power 0 k = 1 := by simp [power]

@[simp] theorem power_full (k : ℕ) : power 96 k = k := by norm_num [power]

theorem power_add (i j : ℤ) {k : ℕ} (hk : 0 < k) :
    power (i + j) k = power i k * power j k := by
  rw [power, power, power, Int.cast_add, add_div, Real.rpow_add (by positivity)]

theorem power_cancel (i : ℤ) {k : ℕ} (hk : 0 < k) : power i k * power (-i) k = 1 := by
  rw [← power_add _ _ hk, add_neg_cancel, power_zero]

def Rate (f : ℕ → ℝ) (i : ℤ) : Prop := f =O[atTop] power i

namespace Rate

variable {f g : ℕ → ℝ} {i j : ℤ}

theorem base (i : ℤ) : Rate (power i) i := isBigO_refl _ _

theorem side : Rate (fun k : ℕ => (k : ℝ)) 96 := by
  rw [← show power 96 = fun k : ℕ => (k : ℝ) from funext power_full]
  exact base _

theorem scale (h : Rate f i) (a : ℝ) : Rate (fun k => a * f k) i :=
  IsBigO.const_mul_left h a

theorem const (a : ℝ) : Rate (fun _ => a) 0 := by
  simpa using (base 0).scale a

theorem add (h : Rate f i) (b : Rate g i) : Rate (fun k => f k + g k) i :=
  IsBigO.add h b

theorem mul (h : Rate f i) (b : Rate g j) : Rate (fun k => f k * g k) (i + j) := by
  apply (IsBigO.mul h b).congr' Filter.EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  exact (power_add i j hk).symm

theorem product (h : Rate f i) (b : Rate g j) (n : ℤ) (eq : i + j = n) :
    Rate (fun k => f k * g k) n := eq ▸ h.mul b

theorem sq (h : Rate f i) : Rate (fun k => f k ^ 2) (i + i) := by
  simpa only [pow_two] using h.mul h

theorem bound (h : Rate f i) : ∃ a > (0 : ℝ), ∀ᶠ k in atTop, |f k| ≤ a * power i k := by
  obtain ⟨a, pa, ba⟩ := isBigO_iff'.mp h
  refine ⟨a, pa, ?_⟩
  filter_upwards [ba, eventually_gt_atTop (0 : ℕ)] with k b hk
  rwa [Real.norm_eq_abs, Real.norm_of_nonneg (power_pos i hk).le] at b

theorem root (h : Rate f i) (j : ℤ) (eq : i = j + j) :
    Rate (fun k => Real.sqrt (f k)) j := by
  obtain ⟨a, pa, ba⟩ := h.bound
  apply IsBigO.of_bound (Real.sqrt a)
  filter_upwards [ba, eventually_gt_atTop (0 : ℕ)] with k b hk
  rw [eq, power_add _ _ hk, ← pow_two] at b
  have cmp := Real.sqrt_le_sqrt ((le_abs_self _).trans b)
  rwa [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (power_pos j hk).le,
    ← Real.sqrt_sq (power_pos j hk).le, ← Real.sqrt_mul pa.le]

theorem relax (h : Rate f i) (j : ℤ) (le : i ≤ j) : Rate f j := by
  apply IsBigO.trans h (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have pos : 0 < k := hk
  rw [one_mul, Real.norm_of_nonneg (power_pos i pos).le, Real.norm_of_nonneg (power_pos j pos).le]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk)
    (div_le_div_of_nonneg_right (by exact_mod_cast le) (by norm_num))

theorem small (h : Rate f i) (j : ℤ) (lt : i < j) {a : ℝ} (pa : 0 < a) :
    ∀ᶠ k in atTop, f k ≤ a * power j k := by
  have o : power i =o[atTop] power j := by
    apply isLittleO_of_tendsto' (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
      exact fun he => False.elim ((power_pos j hk).ne' he))
    have p : 0 < ((j : ℝ) - i) / 96 := by
      exact div_pos (sub_pos.mpr (by exact_mod_cast lt)) (by norm_num)
    apply ((tendsto_rpow_neg_atTop p).comp tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    simp only [Function.comp_apply, power, ← Real.rpow_sub (by positivity : 0 < (k : ℝ))]
    congr 1
    ring
  filter_upwards [(IsBigO.trans_isLittleO h o).def pa, eventually_gt_atTop (0 : ℕ)] with k b hk
  rw [Real.norm_of_nonneg (power_pos j hk).le, Real.norm_eq_abs] at b
  exact (le_abs_self _).trans b

theorem vanishes (h : Rate f i) (lt : i < 0) {a : ℝ} (pa : 0 < a) :
    ∀ᶠ k in atTop, f k ≤ a := by simpa using h.small 0 lt pa

end Rate

end SquarePacking.Deficiency.OrderedCover
