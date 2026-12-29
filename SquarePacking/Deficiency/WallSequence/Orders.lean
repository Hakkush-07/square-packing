module

public import SquarePacking.Deficiency.WallSequence.Limits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Power estimates for the local comparison -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open Filter

namespace Price

/-- Normalized limits with exponents measured in units of 1/144.
This common denominator includes the return depth and the two grid scales. -/
def At (E f : ℕ → ℝ) (i : ℤ) (a : ℝ) :=
  Tendsto (fun k => f k / E k ^ ((i : ℝ) / 144)) atTop (𝓝 a)

namespace At

variable {E f g : ℕ → ℝ} {i j : ℤ} {a b : ℝ}

theorem of_limit (t : Tendsto f atTop (𝓝 a)) : At E f 0 a := by
  simpa [At] using t

theorem const (E : ℕ → ℝ) (a : ℝ) : At E (fun _ => a) 0 a := of_limit tendsto_const_nhds

theorem power (p : ∀ k, 0 < E k) (i : ℤ) {r : ℝ} (eq : r = i / (144 : ℝ)) :
    At E (fun k => E k ^ r) i 1 := by
  subst r
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun k =>
    (div_self (Real.rpow_pos_of_pos (p k) _).ne').symm)

theorem full (p : ∀ k, 0 < E k) : At E E 144 1 := by
  simpa using (power p 144 (r := 1) (by norm_num))

theorem add (h : At E f i a) (t : At E g i b) :
    At E (fun k => f k + g k) i (a + b) := by
  unfold At at *
  simpa only [add_div] using h.add t

theorem mul (h : At E f i a) (t : At E g j b) (p : ∀ k, 0 < E k) :
    At E (fun k => f k * g k) (i + j) (a * b) := by
  unfold At at *
  refine (h.mul t).congr' (Eventually.of_forall fun k => ?_)
  dsimp only
  rw [Int.cast_add, add_div, Real.rpow_add (p k), div_mul_div_comm]

theorem div (h : At E f i a) (t : At E g j b) (p : ∀ k, 0 < E k) (nb : b ≠ 0) :
    At E (fun k => f k / g k) (i - j) (a / b) := by
  unfold At at *
  refine (h.div t nb).congr' (Eventually.of_forall fun k => ?_)
  dsimp only [Pi.div_apply]
  rw [Int.cast_sub, sub_div, Real.rpow_sub (p k), div_div_div_comm]

theorem scale (h : At E f i a) (c : ℝ) : At E (fun k => c * f k) i (c * a) := by
  unfold At at *
  simpa only [← mul_div_assoc] using h.const_mul c

theorem right (h : At E f i a) (c : ℝ) : At E (fun k => f k * c) i (a * c) := by
  simpa only [mul_comm c] using h.scale c

theorem over (h : At E f i a) (c : ℝ) : At E (fun k => f k / c) i (a / c) := by
  simpa only [div_eq_mul_inv] using h.right c⁻¹

theorem raise (h : At E f i a) (top : Tendsto E atTop atTop) (j : ℤ) (lt : i < j) :
    At E f j 0 := by
  have pos : 0 < ((j : ℝ) - i) / 144 :=
    div_pos (sub_pos.mpr (by exact_mod_cast lt)) (by norm_num)
  have z := (tendsto_rpow_neg_atTop pos).comp top
  unfold At at *
  have s := h.mul z
  rw [mul_zero] at s
  refine s.congr' ?_
  filter_upwards [top.eventually (eventually_gt_atTop 0)] with k pk
  simp only [Function.comp_apply, div_eq_mul_inv, ← Real.rpow_neg pk.le, mul_assoc,
    ← Real.rpow_add pk]
  congr 2
  ring

theorem small (h : At E f i 0) {r : ℝ} (eq : r = i / (144 : ℝ))
    (p : ∀ k, 0 < E k) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ k in atTop, f k ≤ ε * E k ^ r := by
  subst r
  exact (h.eventually (ge_mem_nhds pe)).mono fun k hk =>
    (div_le_iff₀ (Real.rpow_pos_of_pos (p k) _)).mp hk

theorem four (h : At E f i a) (p : ∀ k, 0 < E k) :
    At E (fun k => f k ^ 4) (i+i+(i+i)) (a ^ 4) := by
  simpa only [show (4:ℕ) = 2 + 2 by rfl, pow_add, pow_two] using (h.mul h p).mul (h.mul h p) p

theorem sq (h : At E f i a) (p : ∀ k, 0 < E k) :
    At E (fun k => f k ^ 2) (i+i) (a ^ 2) := by
  simpa only [pow_two] using h.mul h p

end At

end Price

end SquarePacking.Deficiency.WallSequence
