module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Passing from smoothed steps to arc discrepancy

A positive circle measure of mass m has a periodic discrepancy primitive
that can drop by at most m times the distance. Short steps convert the
smoothed inequalities into bounds on two whole intervals. One longer
step, repeated with the same averaging width, connects those intervals.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.Covering

def windowMean (F : ℝ → ℝ) (b x : ℝ) := (∫ t in x..x + b, F t) / b

def WindowStep (F : ℝ → ℝ) (E s : ℝ) : Prop :=
  ∃ b, 0 < b ∧ b ≤ s ^ 2 ∧
    ∀ x, windowMean F b (x + s) ≤ windowMean F b x + E / s

structure PhaseBounds (F : ℝ → ℝ) (m : ℝ) : Prop where
  mass : 0 ≤ m
  period : Function.Periodic F 1
  localInt : ∀ x y, IntervalIntegrable F volume x y
  drop : ∀ x y, x ≤ y → F x ≤ F y + m * (y - x)

structure Phase (F : ℝ → ℝ) (m E : ℝ) : Prop extends PhaseBounds F m where
  error : 0 ≤ E
  step : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → WindowStep F E s

variable {F : ℝ → ℝ} {m E u : ℝ}

theorem PhaseBounds.mean_le (P : PhaseBounds F m) {b x A : ℝ} (hb : 0 < b)
    (h : ∀ y ∈ Icc x (x + b), F y ≤ A) : windowMean F b x ≤ A := by
  have le := intervalIntegral.integral_mono_on (by linarith : x ≤ x + b)
    (P.localInt ..) (intervalIntegrable_const (c := A)) h
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_comm b] at le
  exact (div_le_iff₀ hb).mpr le

theorem PhaseBounds.le_mean (P : PhaseBounds F m) {b x A : ℝ} (hb : 0 < b)
    (h : ∀ y ∈ Icc x (x + b), A ≤ F y) : A ≤ windowMean F b x := by
  have le := intervalIntegral.integral_mono_on (by linarith : x ≤ x + b)
    (intervalIntegrable_const (c := A)) (P.localInt ..) h
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_comm b] at le
  exact (le_div_iff₀ hb).mpr le

namespace Phase

/-- Both endpoints can be displaced by a whole averaging width.
This one-sided comparison includes jumps of the primitive. -/
private theorem short (P : PhaseBounds F m) {ε : ℝ} (he : 0 ≤ E)
    (steps : ∀ s : ℝ, 0 < s → s ≤ ε → WindowStep F E s) (hu : 0 < u) (small : 2 * u ≤ ε)
    (X Y : ℝ) (lo : X - 4 * u ^ 2 + u ≤ Y) (hi : Y ≤ X - 4 * u ^ 2 + 2 * u) :
    F Y ≤ F X + 8 * m * u ^ 2 + E / u := by
  let s := Y - (X - 4 * u ^ 2)
  have l : u ≤ s := by unfold s; linarith
  have h : s ≤ 2 * u := by unfold s; linarith
  obtain ⟨b, hb, le, step⟩ := steps s (hu.trans_le l) (h.trans small)
  have width : b ≤ 4 * u ^ 2 := by nlinarith
  have left : windowMean F b (X - 4 * u ^ 2) ≤ F X + m * (4 * u ^ 2) := by
    apply P.mean_le hb
    intro z hz
    exact (P.drop z X (by linarith [hz.2])).trans (by
      gcongr
      · exact P.mass
      · linarith [hz.1])
  have right : F Y - m * (4 * u ^ 2) ≤ windowMean F b Y := by
    apply P.le_mean hb
    intro z hz
    have aux := mul_le_mul_of_nonneg_left (show z - Y ≤ 4 * u ^ 2 by linarith [hz.2]) P.mass
    linarith only [P.drop Y z hz.1, aux]
  have jump := step (X - 4 * u ^ 2)
  rw [show X - 4 * u ^ 2 + s = Y by unfold s; ring] at jump
  linarith only [jump, left, right, div_le_div_of_nonneg_left he hu l]

theorem iterate {b t : ℝ}
    (step : ∀ x, windowMean F b (x + t) ≤ windowMean F b x + E / t) (x : ℝ) (q : ℕ) :
    windowMean F b (x + q * t) ≤ windowMean F b x + q * (E / t) := by
  induction q with
  | zero => simp
  | succ q ih =>
    push_cast
    rw [add_mul, one_mul, ← add_assoc, add_mul, one_mul, ← add_assoc]
    exact (step _).trans (add_le_add_left ih _)

private theorem cross (P : PhaseBounds F m) {ε w : ℝ} (he : 0 ≤ E)
    (steps : ∀ s : ℝ, 0 < s → s ≤ ε → WindowStep F E s)
    (hu : 0 < u) (small : u ≤ 1 / 4) (reach : Real.sqrt u ≤ ε) (fitWidth : u ≤ w)
    {X Y A B : ℝ} (left : ∀ z ∈ Icc X (X + w), F z ≤ A)
    (right : ∀ z ∈ Icc Y (Y + w), B ≤ F z) : B ≤ A + 9 * E / u := by
  let a := 1 + Int.fract (Y - X)
  have ha : 1 ≤ a := le_add_of_nonneg_right (Int.fract_nonneg _)
  have ha' : a ≤ 2 := by unfold a; linarith [Int.fract_lt_one (Y - X)]
  let q := ⌈2 / Real.sqrt u⌉₊
  have root : 0 < Real.sqrt u := by positivity
  have sq := Real.sq_sqrt hu.le
  have l : 2 ≤ q * Real.sqrt u := (div_le_iff₀ root).mp (Nat.le_ceil _)
  have h : q * Real.sqrt u ≤ 3 := by
    have round : (q : ℝ) < 2 / Real.sqrt u + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ root] at round
    nlinarith
  have qp : (0 : ℝ) < q := pos_of_mul_pos_left (by linarith : 0 < q * Real.sqrt u) root.le
  let t := a / q
  have eq : q * t = a := mul_div_cancel₀ _ qp.ne'
  have ht : 0 < t := by unfold t; positivity
  have rt : t ≤ Real.sqrt u := (div_le_iff₀ qp).mpr (by linarith)
  obtain ⟨b, hb, wb, step⟩ := steps t ht (rt.trans reach)
  have fit : b ≤ w := by nlinarith
  have upper := P.mean_le (x := X) hb (fun z hz =>
    left z ⟨hz.1, hz.2.trans (by linarith)⟩)
  have lower : B ≤ windowMean F b (X + q * t) := by
    apply P.le_mean hb
    intro z hz
    let n := ⌊Y - X⌋ - 1
    have shift : X + q * t + n = Y := by
      rw [eq]
      unfold a n
      push_cast
      linarith only [Int.fract_add_floor (Y - X)]
    rw [← P.period.int_mul n z, mul_one]
    exact right _ ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have cost : q * (E / t) ≤ 9 * E / u := by
    have qu : (q : ℝ) ^ 2 * u ≤ 9 := by
      rw [← sq, ← mul_pow]
      nlinarith
    have le : (q : ℝ) * u ≤ 9 * t := by
      apply le_of_mul_le_mul_left _ qp
      nlinarith
    field_simp
    linarith only [mul_le_mul_of_nonneg_left le he]
  exact lower.trans ((iterate step _ q).trans (add_le_add upper cost))

/-- The two short intervals have length u. The connecting step can be
shortened independently to respect a restriction on the available sines. -/
theorem restricted (P : PhaseBounds F m) {ε w : ℝ} (he : 0 ≤ E)
    (steps : ∀ s : ℝ, 0 < s → s ≤ ε → WindowStep F E s)
    (small : 2 * u ≤ ε) (cap : ε ≤ 1 / 2)
    (hw : 0 < w) (fit : w ≤ u) (reach : w ≤ ε ^ 2) (X Y : ℝ) :
    F Y - F X ≤ 16 * m * u ^ 2 + 11 * E / w := by
  have hu := hw.trans_le fit
  have left : ∀ z ∈ Icc (X - 4 * u ^ 2 + u) (X - 4 * u ^ 2 + u + u),
      F z ≤ F X + 8 * m * u ^ 2 + E / u := by
    intro z hz
    exact short P he steps hu small X z hz.1 (by linarith [hz.2])
  have right : ∀ z ∈ Icc (Y + 4 * u ^ 2 - 2 * u) (Y + 4 * u ^ 2 - 2 * u + u),
      F Y - 8 * m * u ^ 2 - E / u ≤ F z := by
    intro z hz
    linarith only [short P he steps hu small z Y (by linarith [hz.2]) (by linarith [hz.1])]
  have le := cross P he steps hw (by linarith)
    (by nlinarith [Real.sq_sqrt hw.le, Real.sqrt_nonneg w]) fit left right
  rw [mul_div_assoc] at le
  rw [mul_div_assoc (11 : ℝ)]
  linarith only [le, div_le_div_of_nonneg_left he hw fit]

theorem oscillation (P : Phase F m E) (hu : 0 < u) (small : u ≤ 1 / 4) (X Y : ℝ) :
    F Y - F X ≤ 16 * m * u ^ 2 + 11 * E / u :=
  restricted P.toPhaseBounds P.error P.step (by linarith) le_rfl hu le_rfl (by linarith) X Y

end Phase

end SquarePacking.Covering
