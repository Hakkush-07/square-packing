module

public import SquarePacking.SquareCovering.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The periodic test at a side just above an integer -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace SquarePacking.SquareCovering

namespace Stripe

/-- A period has unit mass, all in the first `r` units. Use `r = 1`
at integer sides so that the same test also applies there. -/
def weight (r x : ℝ) : ℝ := if Int.fract x < r then r⁻¹ else 0

variable {r : ℝ}

theorem measurable (r : ℝ) : Measurable (weight r) :=
  Measurable.ite (measurableSet_lt measurable_fract measurable_const)
    measurable_const measurable_const

theorem range (hr : 0 < r) (x : ℝ) : weight r x ∈ Icc (0 : ℝ) r⁻¹ := by
  unfold weight
  split <;> simp [hr.le]

theorem periodic (r) : Function.Periodic (weight r) 1 :=
  fun x => by simp [weight, Int.fract_add_one]

theorem integrable (r a b : ℝ) : IntervalIntegrable (weight r) volume a b := by
  rw [intervalIntegrable_iff]
  exact (integrableOn_const (C := r⁻¹) measure_Ioc_lt_top.ne).indicator
    (measurableSet_lt measurable_fract measurable_const)

theorem initial (hr : 0 < r) (h : r ≤ 1) :
    ∫ x in (0 : ℝ)..r, weight r x = 1 := by
  have eq (x : ℝ) (hx : x ∈ Ico 0 r) : weight r x = r⁻¹ := by
    simp [weight, Int.fract_eq_self.mpr ⟨hx.1, hx.2.trans_le h⟩, hx.2]
  rw [intervalIntegral.integral_of_le hr.le, ← integral_Ico_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Ico eq, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ico, sub_zero, max_eq_left hr.le, mul_inv_cancel₀ hr.ne']

theorem one (hr : 0 < r) (h : r ≤ 1) : ∫ x in (0 : ℝ)..1, weight r x = 1 := by
  have eq (x : ℝ) (hx : x ∈ Ico r 1) : weight r x = 0 := by
    simp [weight, Int.fract_eq_self.mpr ⟨hr.le.trans hx.1, hx.2⟩, hx.1.not_gt]
  rw [← intervalIntegral.integral_add_adjacent_intervals (integrable r 0 r) (integrable r r 1),
    initial hr h, intervalIntegral.integral_of_le h, ← integral_Ico_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Ico eq]
  simp

/-- A segment of projected length at most one sees at most one period
of mass. This bound stays uniform as `r` decreases to zero. -/
theorem segment (hr : 0 < r) (h : r ≤ 1) {a b : ℝ} (ab : a ≤ b) (len : b ≤ a + 1) :
    ∫ x in a..b, weight r x ≤ 1 := by
  have cmp := intervalIntegral.integral_mono_interval le_rfl ab len
    (ae_of_all _ fun x => (range hr x).1) (integrable r a (a + 1))
  rwa [(periodic r).intervalIntegral_add_eq a 0, zero_add, one hr h] at cmp

theorem parameters {L : ℝ} (hl : 0 < L) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 1 - r = (⌈L⌉₊ : ℝ) - L ∧
      (∫ x in Icc 0 L, weight r x) = (⌈L⌉₊ : ℝ) := by
  let k := ⌈L⌉₊ - 1
  have hk : (k : ℝ) = (⌈L⌉₊ : ℝ) - 1 := by
    rw [show k = ⌈L⌉₊ - 1 from rfl, Nat.cast_sub (Nat.ceil_pos.mpr hl), Nat.cast_one]
  let r := L - k
  have hr : 0 < r := by unfold r; linarith [Nat.ceil_lt_add_one hl.le]
  have h : r ≤ 1 := by unfold r; linarith [Nat.le_ceil L]
  refine ⟨r, hr, h, by unfold r; linarith, ?_⟩
  have int := (periodic r).intervalIntegral_add_zsmul_eq (k : ℤ) r (integrable r)
  simp only [zsmul_eq_mul, Int.cast_natCast, mul_one, (periodic r).intervalIntegral_add_eq r 0,
    zero_add, one hr h] at int
  rw [show r + k = L by unfold r; ring] at int
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hl.le,
    ← intervalIntegral.integral_add_adjacent_intervals (integrable r 0 r) (integrable r r L),
    initial hr h, int]
  linarith only [hk]

end Stripe

end SquarePacking.SquareCovering
