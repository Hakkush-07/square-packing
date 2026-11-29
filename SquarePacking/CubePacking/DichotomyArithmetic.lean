module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Integer interval tests for the cube dichotomy

The same polynomial expression is evaluated over real variables and over closed
integer intervals. A successful interval comparison proves the corresponding real
inequality for every input in the box.
-/

@[expose] public section

namespace SquarePacking.CubePacking.Dichotomy

structure Interval where
  lo : ℤ
  hi : ℤ
deriving Repr

namespace Interval

def encloses (I : Interval) (x : ℝ) : Prop := I.lo ≤ x ∧ x ≤ I.hi

def point (n : ℤ) : Interval := ⟨n, n⟩
def add (I J : Interval) : Interval := ⟨I.lo + J.lo, I.hi + J.hi⟩
def sub (I J : Interval) : Interval := ⟨I.lo - J.hi, I.hi - J.lo⟩
def maximum (I J : Interval) : Interval := ⟨max I.lo J.lo, max I.hi J.hi⟩

def mul (I J : Interval) : Interval :=
  if 0 ≤ I.lo ∧ 0 ≤ J.lo then
    ⟨I.lo * J.lo, I.hi * J.hi⟩
  else
    let ll := I.lo * J.lo
    let lh := I.lo * J.hi
    let hl := I.hi * J.lo
    let hh := I.hi * J.hi
    ⟨min (min ll lh) (min hl hh), max (max ll lh) (max hl hh)⟩

theorem point_sound (n : ℤ) : (point n).encloses n := ⟨le_rfl, le_rfl⟩

theorem add_sound {I J : Interval} {x y : ℝ} (hx : I.encloses x) (hy : J.encloses y) :
    (I.add J).encloses (x + y) := by
  simpa [encloses, add] using And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

theorem sub_sound {I J : Interval} {x y : ℝ} (hx : I.encloses x) (hy : J.encloses y) :
    (I.sub J).encloses (x - y) := by
  simpa [encloses, sub] using And.intro (sub_le_sub hx.1 hy.2) (sub_le_sub hx.2 hy.1)

theorem maximum_sound {I J : Interval} {x y : ℝ} (hx : I.encloses x) (hy : J.encloses y) :
    (I.maximum J).encloses (max x y) := by
  simpa [encloses, maximum] using And.intro (max_le_max hx.1 hy.1) (max_le_max hx.2 hy.2)

private theorem mul_between {l u x : ℝ} (hl : l ≤ x) (hu : x ≤ u) (y : ℝ) :
    min (y * l) (y * u) ≤ y * x ∧ y * x ≤ max (y * l) (y * u) := by
  rcases le_total 0 y with h | h
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl h),
      (mul_le_mul_of_nonneg_left hu h).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hu h),
      (mul_le_mul_of_nonpos_left hl h).trans (le_max_left _ _)⟩

theorem mul_sound {I J : Interval} {x y : ℝ} (hx : I.encloses x) (hy : J.encloses y) :
    (I.mul J).encloses (x * y) := by
  by_cases hs : 0 ≤ I.lo ∧ 0 ≤ J.lo
  · have hl : 0 ≤ (I.lo : ℝ) := by exact_mod_cast hs.1
    have hr : 0 ≤ (J.lo : ℝ) := by exact_mod_cast hs.2
    have hx₀ := hl.trans hx.1
    simp only [mul, ite_eq_left hs, encloses, Int.cast_mul]
    exact ⟨mul_le_mul hx.1 hy.1 hr hx₀, mul_le_mul hx.2 hy.2 (hr.trans hy.1) (hx₀.trans hx.2)⟩
  unfold mul
  rw [ite_eq_right hs]
  have hl := mul_between hy.1 hy.2 (I.lo : ℝ)
  have hu := mul_between hy.1 hy.2 (I.hi : ℝ)
  have hm := mul_between hx.1 hx.2 y
  simp only [mul_comm y] at hm
  simpa [encloses, or_assoc] using And.intro ((min_le_min hl.1 hu.1).trans hm.1)
    (hm.2.trans (max_le_max hl.2 hu.2))

end Interval

inductive Variable where
  | a | b | c | scale | capacity | radius
deriving Repr

inductive Polynomial where
  | var (v : Variable)
  | number (n : ℕ)
  | add (x y : Polynomial)
  | sub (x y : Polynomial)
  | mul (x y : Polynomial)
  | maximum (x y : Polynomial)

namespace Polynomial

instance : Add Polynomial := ⟨add⟩
instance : Sub Polynomial := ⟨sub⟩
instance : Mul Polynomial := ⟨mul⟩
instance (n : ℕ) : OfNat Polynomial n := ⟨number n⟩

def bounds (v : Variable → Interval) : Polynomial → Interval
  | var i => v i
  | number n => Interval.point n
  | add x y => (bounds v x).add (bounds v y)
  | sub x y => (bounds v x).sub (bounds v y)
  | mul x y => (bounds v x).mul (bounds v y)
  | maximum x y => (bounds v x).maximum (bounds v y)

noncomputable def value (v : Variable → ℝ) : Polynomial → ℝ
  | var i => v i
  | number n => n
  | add x y => value v x + value v y
  | sub x y => value v x - value v y
  | mul x y => value v x * value v y
  | maximum x y => max (value v x) (value v y)

@[simp] theorem value_add (v : Variable → ℝ) (x y : Polynomial) :
    (x + y).value v = x.value v + y.value v := rfl

@[simp] theorem value_sub (v : Variable → ℝ) (x y : Polynomial) :
    (x - y).value v = x.value v - y.value v := rfl

@[simp] theorem value_mul (v : Variable → ℝ) (x y : Polynomial) :
    (x * y).value v = x.value v * y.value v := rfl

@[simp] theorem value_ofNat (v : Variable → ℝ) (n : ℕ) :
    (OfNat.ofNat n : Polynomial).value v = (n : ℝ) := rfl

theorem sound {I : Variable → Interval} {v : Variable → ℝ} (h : ∀ i, (I i).encloses (v i))
    (p : Polynomial) : (p.bounds I).encloses (p.value v) := by
  induction p with
  | var i => exact h i
  | number n => simpa [bounds, value] using Interval.point_sound (n : ℤ)
  | add x y hx hy => exact Interval.add_sound hx hy
  | sub x y hx hy => exact Interval.sub_sound hx hy
  | mul x y hx hy => exact Interval.mul_sound hx hy
  | maximum x y hx hy => exact Interval.maximum_sound hx hy

end Polynomial

inductive Test where
  | le (x y : Polynomial)
  | lt (x y : Polynomial)
  | both (p q : Test)
  | either (p q : Test)

namespace Test

def check (v : Variable → Interval) : Test → Bool
  | le x y => decide ((x.bounds v).hi ≤ (y.bounds v).lo)
  | lt x y => decide ((x.bounds v).hi < (y.bounds v).lo)
  | both p q => check v p && check v q
  | either p q => check v p || check v q

def holds (v : Variable → ℝ) : Test → Prop
  | le x y => x.value v ≤ y.value v
  | lt x y => x.value v < y.value v
  | both p q => holds v p ∧ holds v q
  | either p q => holds v p ∨ holds v q

theorem sound {I : Variable → Interval} {v : Variable → ℝ} (h : ∀ i, (I i).encloses (v i))
    {p : Test} (hp : p.check I = true) : p.holds v := by
  induction p with
  | le x y =>
    have he := of_decide_eq_true hp
    exact (x.sound h).2.trans ((Int.cast_le.mpr he).trans (y.sound h).1)
  | lt x y =>
    have he := of_decide_eq_true hp
    exact (x.sound h).2.trans_lt ((Int.cast_lt.mpr he).trans_le (y.sound h).1)
  | both p q ih jh =>
    exact ⟨ih (Bool.and_eq_true_iff.mp hp).1, jh (Bool.and_eq_true_iff.mp hp).2⟩
  | either p q ih jh => exact (Bool.or_eq_true_iff.mp hp).imp ih jh

end Test

def inputs {α : Type*} (a b c d k r : α) : Variable → α
  | .a => a
  | .b => b
  | .c => c
  | .scale => d
  | .capacity => k
  | .radius => r

noncomputable def scaled (a b c d k r : ℝ) : Variable → ℝ :=
  inputs (a * d) (b * d) (c * d) d (k * d) (r * d)

local notation "A" => Polynomial.var Variable.a
local notation "B" => Polynomial.var Variable.b
local notation "C" => Polynomial.var Variable.c
local notation "D" => Polynomial.var Variable.scale
local notation "K" => Polynomial.var Variable.capacity
local notation "R" => Polynomial.var Variable.radius
local infix:50 " ≼ " => Test.le
local infixr:35 " ⋏ " => Test.both
local infixr:32 " ⋎ " => Test.either

def score (left right budget : Polynomial) : Test :=
  let l := Polynomial.maximum 0 left
  let u := Polynomial.maximum 0 right
  (3 * D * (l + u) ≼ B * budget) ⋎ (3 * D * (l * l + u * u) ≼ 16 * B * C * budget)

def bottom : Test := score (8 * (D - A)) (8 * (B + C - D)) (8 * (A + 3 * (B + C) - 3 * D))
def mixed : Test :=
  score (4 * (B + C - A) + D - 4 * K) (4 * (B + C - A) - D + 4 * K)
    (18 * D - 16 * A + 24 * K)

def enough : Test := (7 * D - 4 * (A + B + C) ≼ 4 * K) ⋏ ((D ≼ 4 * K) ⋎ mixed)

def aligned : Test :=
  let r₂ := D * D - C * C
  Test.lt 0 R ⋏ (R * R ≼ r₂) ⋏ (2 * A * C * D ≼ B * r₂) ⋏ (K ≼ A + B + C) ⋏
    (2 * (A * B * D + C * r₂) ≼ (A + B + C - K) * R * D)

def diagonal : Test :=
  let s := B + C
  let r₂ := 2 * D * D - s * s
  let n := A * Polynomial.maximum (A * s) ((B - C) * D) +
    B * Polynomial.maximum (D * D - B * s) (A * D) + C * Polynomial.maximum (D * D - C * s) (A * D)
  Test.lt 0 R ⋏ (2 * R * R ≼ r₂) ⋏ (s * (D * D + 2 * C * C) ≼ 4 * C * D * D) ⋏
    (2 * A * A * s * s ≼ D * D * r₂) ⋏ (K ≼ A + B + C) ⋏ (n ≼ (A + B + C - K) * R * D)

end SquarePacking.CubePacking.Dichotomy
