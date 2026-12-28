module

public import SquarePacking.Finite.FiveUnits.Layers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Fractional ranges for the five-unit correction

Rows use an upper bound R on the fractional part of the side. The
triangular test also takes a lower bound X on m/r - k. The signed test
uses lower bounds on k and m and an integer exponent for the multiplier.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Finite.FiveUnits

def base (X : ℝ) := 0.047 * X / 11
def tail (R : ℝ) := 0.047 / (2.2 * R)
def loss (R : ℝ) := 0.502 * 0.047 * 11 / ((1 - R) * 1.15 ^ 2)

/-- Each comparison needs only one triangular row. -/
def Bridge (R X : ℝ) : Prop :=
  0 < R ∧ R ≤ 0.7 ∧ 0 ≤ X ∧ Valid (base X) (tail R) (loss R)

/-- The five rows used by the finite checker. -/
theorem bridge_rows : Bridge 0.244 247 ∧ Bridge 0.290 250 ∧ Bridge 0.322 251 ∧
    Bridge 0.450 257 ∧ Bridge 0.7 277 := by
  norm_num [Bridge]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals constructor <;> norm_num [base, tail, loss]

/-- The three lower bounds and the exponent in the signed test. -/
structure Row where
  k : ℕ
  m : ℕ
  R : ℝ
  N : ℕ

namespace Row

variable (a : Row)

def A := 2 * a.k * 0.047 * a.m / (11 * ((a.m : ℝ) + 5)) -
  1.004 * 0.047 ^ 3 * 1156 / (11 * (1 - a.R) ^ 2)
def b := 2 * a.k * 0.047 * 5 / (11 * ((a.m : ℝ) + 5))
def C := 1.004 * 0.047 * 11 / (1.15 * (1 - a.R)) ^ 2
def c := 4 * (0.5 + 1.05 * a.R) / (1 - a.R)
def d (s : ℝ) := a.c + a.b * s / a.N
def J (s : ℝ) := (1 + a.b * s / (a.N * a.c)) ^ a.N
def w (s : ℝ) := a.J s / a.d s
def W (s : ℝ) := (a.J 1 - a.J s) / a.b
def U (s : ℝ) := 1 - (a.A - a.C) * a.W s / a.J s
def M (s : ℝ) := (a.C + (a.b + a.A - a.C) / a.J s) / a.d s
def Y (s : ℝ) := max 0 (2 * a.W s - s * a.w s)

/-- The two interval tests on a fixed row. No packing data enter here. -/
structure Checked : Prop where
  positive : 0 < a.R
  range : a.R ≤ 0.05
  exponent : 1 ≤ a.N
  energy : 0 ≤ a.C
  gap : a.C < a.A
  slope : 6.32 * 0.047 / (1 - a.R) ≤ a.b / a.N
  test : ∀ s ∈ Set.Icc (0 : ℝ) 1, a.C * a.Y s * (a.U s + s * a.M s) ≤ a.J s
  strict : 1 < a.A * (∫ s in (0 : ℝ)..1, a.w s) -
    a.C * (∫ s in (0 : ℝ)..1, s * a.Y s * a.M s ^ 2)

end Row

/-- The inputs from the geometric flux argument and the layer integrals.
The small and middle tests are required only for the indicated ranges. -/
structure Estimates (k m r : ℝ) : Prop where
  middle : ∀ {R X : ℝ}, Bridge R X → r ≤ R → (k + X) * r ≤ m →
    ∃ t : LinearTest (base X) (tail R) (loss R) 0.095,
      t.energy ≤ 1.15 ^ 2 ∧ t.energy ≤ 4 * (base X + tail R) ^ 2 / 27 +
        (base X + tail R) * t.excess / 2 + t.excess ^ 2
  small : ∀ {a : Row}, a.Checked → a.k ≤ k → a.m ≤ m → r ≤ a.R →
    Nonempty (SignedTest a.A a.b a.C a.J a.w a.M a.U a.Y)
  high : 610 ≤ k → 0.7 ≤ r → r ≤ 0.927 → (k + 603) * r ≤ m →
    ∃ t : LinearTest 1.751 0 1.59 0.061, UpperLayers t.excess t.energy
  contraction : 32 ≤ k + 1 → 1 - r ≤ 0.015 * (1.0103 * (k + 1) - 25.44) →
    2197817169088645079 / 312500000000000000 +
      2 * (k + 1 - 13.864) * (1 - r) - (1 - r) ^ 2 < (k + 1) ^ 2 - (k ^ 2 + m)

variable {k m r : ℝ}

theorem Estimates.exclude_middle (h : Estimates k m r) {R X : ℝ}
    (v : Bridge R X) (hr : r ≤ R) (hx : (k + X) * r ≤ m) : False := by
  obtain ⟨t, total, split⟩ := h.middle v hr hx
  exact triangular v.2.2.2 t total split

theorem Estimates.exclude_small (h : Estimates k m r) {a : Row} (v : a.Checked)
    (hk : a.k ≤ k) (hm : a.m ≤ m) (hr : r ≤ a.R) : False := by
  obtain ⟨t⟩ := h.small v hk hm hr
  exact v.strict.not_ge (signed_budget t v.energy v.test)

/-- For finite counts both tests can be selected before the side is known. -/
def Selected (k m : ℝ) : Prop :=
  (∃ R X, Bridge R X ∧ m + 5 ≤ 2 * k * R ∧ X * (m + 5) ≤ k * (m - 5)) ∨
  (∃ a : Row, a.Checked ∧ a.k ≤ k ∧ a.m ≤ m ∧ m + 5 ≤ 2 * k * a.R)

theorem finite_exclusion (h : Estimates k m r) (hk : 0 < k)
    (area : (k + r) ^ 2 ≤ k ^ 2 + m + 5) (pick : Selected k m) : False := by
  have hr : 2 * k * r ≤ m + 5 := by nlinarith [sq_nonneg r]
  have bound (R : ℝ) (le : m + 5 ≤ 2 * k * R) : r ≤ R :=
    le_of_mul_le_mul_left (hr.trans le) (by positivity)
  rcases pick with ⟨R, X, v, le, pay⟩ | ⟨a, v, low, off, le⟩
  · apply h.exclude_middle v (bound R le)
    apply le_of_mul_le_mul_left _ (show 0 < 2 * k by positivity)
    linarith only [pay, mul_le_mul_of_nonneg_left hr (add_nonneg hk.le v.2.2.1)]
  · exact h.exclude_small v low off (bound a.R le)

/-- Only three of the signed tests are needed beyond the uniform cutoff. -/
def UniformChecks : Prop :=
  (Row.mk 610 1 0.005 14).Checked ∧ (Row.mk 500 2 0.01 10).Checked ∧
    (Row.mk 400 5 0.02 5).Checked

theorem uniform_exclusion (h : Estimates k m r) (tests : UniformChecks)
    (hk : 610 ≤ k) (hm : 1 ≤ m) (two : m = 1 ∨ 2 ≤ m) (five : m ≤ 4 ∨ 5 ≤ m)
    (area : (k + r) ^ 2 ≤ k ^ 2 + m + 5) : False := by
  rcases le_total r 0.02 with low | low
  · have hr : 2 * k * r ≤ m + 5 := by nlinarith
    rcases two with one | two
    · apply h.exclude_small tests.1
      all_goals norm_num; nlinarith
    rcases five with four | five
    · apply h.exclude_small tests.2.1
      all_goals norm_num; nlinarith
    · apply h.exclude_small tests.2.2
      all_goals norm_num; linarith
  rcases le_total r 0.7 with mid | mid
  · apply h.exclude_middle bridge_rows.2.2.2.2 mid
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr low)]
  rcases le_total r 0.927 with up | up
  · have hx : (k + 603) * r ≤ m := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr mid),
        sq_nonneg (r - 0.7)]
    obtain ⟨t, he⟩ := h.high hk mid up hx
    exact upper t he
  have final := h.contraction (by linarith) (by linarith)
  linarith only [area, up, final]

end SquarePacking.Finite.FiveUnits
