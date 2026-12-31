module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The unique minimum of the leading covering cost -/

@[expose] public section
noncomputable section

namespace SquarePacking.SquareCovering.Sharp

open Real

def coefficient : ℝ := 20 / (3 : ℝ) ^ (3 / 5 : ℝ)

def optimizer : ℝ := (12 * √2) ^ (2 / 5 : ℝ)

def cost (b : ℝ) := 2 * b + 16 * √2 / (√b) ^ 3

theorem coefficient_pos : 0 < coefficient := by unfold coefficient; positivity

theorem coefficient_pow : coefficient ^ 5 = 20 ^ 5 / 27 := by
  unfold coefficient
  rw [div_pow, ← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem optimizer_pos : 0 < optimizer := by unfold optimizer; positivity

theorem root_fifth : (√optimizer) ^ 5 = 12 * √2 := by
  have hp : 0 < 12 * √2 := by positivity
  unfold optimizer
  rw [sqrt_eq_rpow,← rpow_mul hp.le,← rpow_mul_natCast hp.le,
    show (2 / 5 : ℝ) * (1 / 2) * (5 : ℕ) = 1 by norm_num,rpow_one]

theorem optimizer_pow : optimizer ^ 5 = 288 := by
  have h := congrArg (fun x : ℝ => x ^ 2) root_fifth
  rw [← pow_mul, Nat.mul_comm, pow_mul, sq_sqrt optimizer_pos.le,
    mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
  norm_num at h
  exact h

theorem coefficient_eq : coefficient = 10 / 3 * optimizer := by
  have hp := optimizer_pos
  apply (pow_left_inj₀ coefficient_pos.le (by positivity) (by decide : 5 ≠ 0)).mp
  rw [coefficient_pow, mul_pow, optimizer_pow]
  norm_num

/-- Two bands of stacks and four ends give `cost`. The equality case
fixes the wall slope, without any lower bound on covers. -/
theorem minimum {b : ℝ} (p : 0 < b) :
    coefficient ≤ cost b ∧ (cost b = coefficient ↔ b = optimizer) := by
  have hp := optimizer_pos
  let x := √b
  let y := √optimizer
  have px : 0 < x := sqrt_pos.mpr p
  have py : 0 < y := sqrt_pos.mpr hp
  have hx : x ^ 2 = b := sq_sqrt p.le
  have hy : y ^ 2 = optimizer := sq_sqrt hp.le
  have f : y ^ 5 = 12 * √2 := root_fifth
  have idn : 3 * x ^ 3 * (cost b - coefficient) =
      (x - y) ^ 2 * (6*x^3 + 12*x^2*y + 8*x*y^2 + 4*y^3) := by
    rw [coefficient_eq]
    change 3 * x ^ 3 * ((2*b + 16*√2/x^3) - 10/3 * optimizer) = _
    rw [← hx,← hy,show 16 * √2 = 4/3 * y^5 by rw [f]; ring]
    field_simp
    ring
  have pos : 0 < 3 * x ^ 3 := by positivity
  have rest : 0 < 6*x^3 + 12*x^2*y + 8*x*y^2 + 4*y^3 := by positivity
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (by rw [idn]; exact mul_nonneg (sq_nonneg _) rest.le) pos),?_⟩
  constructor
  · intro eq
    rw [eq,sub_self,mul_zero] at idn
    have q := (mul_eq_zero.mp idn.symm).resolve_right rest.ne'
    exact (sqrt_inj p.le hp.le).mp (sub_eq_zero.mp (sq_eq_zero_iff.mp q))
  intro eq
  have same : x = y := congrArg Real.sqrt eq
  have z : (x - y) ^ 2 = 0 := by rw [same,sub_self]; norm_num
  rw [z,zero_mul] at idn
  exact sub_eq_zero.mp ((mul_eq_zero.mp idn).resolve_left pos.ne')

end SquarePacking.SquareCovering.Sharp
