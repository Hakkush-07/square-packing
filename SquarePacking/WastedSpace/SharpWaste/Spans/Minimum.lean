module

public import SquarePacking.WastedSpace.FourAngles.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The scalar minimum for a single direction

The construction and the lower estimate use the same coefficient.
A factorization gives the minimum, including its equality case.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Real FourAngles

def optimizer (r : ℝ) := (scaleFactor (1 - r)) ^ (2 / 5 : ℝ)

def directionalCost (r b : ℝ) := 2 * b + 16 * √2 * (1 - r) / (√b) ^ 3

variable {r b : ℝ}

theorem optimizer_pos (h : r < 1) : 0 < optimizer r :=
  rpow_pos_of_pos (factor_pos (sub_pos.mpr h)) _

theorem root_fifth (h : r < 1) : (√(optimizer r)) ^ 5 = 12 * √2 * (1 - r) := by
  have hp := factor_pos (sub_pos.mpr h)
  unfold optimizer
  rw [sqrt_eq_rpow,← rpow_mul hp.le,← rpow_mul_natCast hp.le,
    show (2 / 5 : ℝ) * (1 / 2) * (5 : ℕ) = 1 by norm_num,rpow_one]
  rfl

theorem cost_identity (h : r < 1) (p : 0 < b) :
    let x := √b
    let y := √(optimizer r)
    3 * x ^ 3 * (directionalCost r b - coefficientAt r) =
      (x - y) ^ 2 * (6*x^3 + 12*x^2*y + 8*x*y^2 + 4*y^3) := by
  intro x y
  have px : 0 < x := sqrt_pos.mpr p
  have hx : x ^ 2 = b := sq_sqrt p.le
  have hy : y ^ 2 = optimizer r := sq_sqrt (optimizer_pos h).le
  have f : y ^ 5 = 12 * √2 * (1-r) := root_fifth h
  change 3 * x ^ 3 * ((2*b + 16*√2*(1-r)/x^3) - 10/3 * optimizer r) = _
  rw [← hx,← hy,show 16 * √2 * (1-r) = 4/3 * y^5 by rw [f]; ring]
  field_simp
  ring

theorem minimum (h : r < 1) (p : 0 < b) :
    coefficientAt r ≤ directionalCost r b ∧
      (directionalCost r b = coefficientAt r ↔ b = optimizer r) := by
  have idn := cost_identity h p
  dsimp only at idn
  have hp := optimizer_pos h
  have pos : 0 < 3 * (√b) ^ 3 := by positivity
  have rest : 0 < 6*(√b)^3 + 12*(√b)^2*√(optimizer r) +
      8*√b*(√(optimizer r))^2 + 4*(√(optimizer r))^3 := by positivity
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (by rw [idn]; exact mul_nonneg (sq_nonneg _) rest.le) pos),?_⟩
  constructor
  · intro eq
    rw [eq,sub_self,mul_zero] at idn
    have q := (mul_eq_zero.mp idn.symm).resolve_right rest.ne'
    exact (sqrt_inj p.le hp.le).mp (sub_eq_zero.mp (sq_eq_zero_iff.mp q))
  rintro rfl
  rw [sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul] at idn
  exact sub_eq_zero.mp ((mul_eq_zero.mp idn).resolve_left pos.ne')

/-- Rational enclosure obtained by comparing fifth powers. -/
theorem half_coefficient :
    7.84052681683115 < coefficientAt (1/2) ∧ coefficientAt (1/2) < 7.84052681683116 := by
  have eq : (coefficientAt (1/2)) ^ 5 = (10/3 : ℝ)^5 * 72 := by
    have hr : (1/2 : ℝ) < 1 := by norm_num
    change (10/3 * optimizer (1/2)) ^ 5 = _
    rw [mul_pow]
    congr 1
    have h := congrArg (fun x : ℝ => x ^ 2) (root_fifth hr)
    rw [← pow_mul, Nat.mul_comm, pow_mul,sq_sqrt (optimizer_pos hr).le,
      mul_pow,mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
    norm_num at h
    exact h
  have p : 0 < coefficientAt (1/2) :=
    mul_pos (by norm_num) (optimizer_pos (by norm_num))
  constructor
  · by_contra! bad
    have b := pow_le_pow_left₀ p.le bad 5
    rw [eq] at b
    norm_num at b
  by_contra! bad
  have b := pow_le_pow_left₀ (by norm_num) bad 5
  rw [eq] at b
  norm_num at b

end SquarePacking.WastedSpace.SharpWaste.Spans
