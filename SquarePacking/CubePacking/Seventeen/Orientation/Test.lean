module

public import SquarePacking.CubePacking.Seventeen.Sorted
public import Mathlib.Data.Nat.Sqrt

/-! # Rational tests for the remaining orientation range

We enclose three nonnegative parameters in the unit cube. The chosen column
has magnitudes (a s, b s, c), with a²+b² = s²+c² = 1. The third parameter
h measures the difference of the other two vertical components, divided by s.
The square root computations only propose bounds. The test checks them by
squaring, including the case of a zero lower bound on the residual width.
-/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.Orientation

def scale : ℕ := 65536

structure Box where
  b₀ : ℕ
  b₁ : ℕ
  c₀ : ℕ
  c₁ : ℕ
  h₀ : ℕ
  h₁ : ℕ

def root : Box := ⟨0, scale, 0, scale, 0, scale⟩

namespace Box
variable (q : Box)

def lower (i : Char) : Box :=
  if i = 'b' then {q with b₁ := (q.b₀ + q.b₁) / 2}
  else if i = 'c' then {q with c₁ := (q.c₀ + q.c₁) / 2}
  else {q with h₁ := (q.h₀ + q.h₁) / 2}

def upper (i : Char) : Box :=
  if i = 'b' then {q with b₀ := (q.b₀ + q.b₁) / 2}
  else if i = 'c' then {q with c₀ := (q.c₀ + q.c₁) / 2}
  else {q with h₀ := (q.h₀ + q.h₁) / 2}

def frac (n : ℕ) : ℚ := (n : ℚ) / scale

def comp (n : ℕ) : ℕ := Nat.sqrt (scale ^ 2 - n ^ 2)

def bL := frac q.b₀
def bU := frac q.b₁
def cL := frac q.c₀
def cU := frac q.c₁
def hL := frac q.h₀
def hU := frac q.h₁
def aL := frac (comp q.b₁)
def aU := frac (comp q.b₀ + 1)
def sL := frac (comp q.c₁)
def sU := frac (comp q.c₀ + 1)
def xL := q.aL * q.sL
def xU := q.aU * q.sU
def yL := q.bL * q.sL
def yU := q.bU * q.sU
def residual : ℚ :=
  let n := (comp q.b₀ + 1) * (comp q.c₀ + 1)
  (Nat.sqrt (scale ^ 4 - n ^ 2) : ℚ) / scale ^ 2

def valid : Bool := decide (
  q.aL ^ 2 + q.bU ^ 2 ≤ 1 ∧ 1 ≤ q.aU ^ 2 + q.bL ^ 2 ∧
  q.sL ^ 2 + q.cU ^ 2 ≤ 1 ∧ 1 ≤ q.sU ^ 2 + q.cL ^ 2 ∧
  (q.residual = 0 ∨ q.residual ^ 2 + q.xU ^ 2 ≤ 1))

def span (h : ℚ) := 1414 / 1000 - 415 / 1000 * h ^ 2

def limit : ℚ := min (1 / 2)
  (1 - (q.xL + max q.residual (q.bL * span q.hU - q.aU * q.cU * q.hU)) / 2)

def atHeight (h : ℚ) := (span h - q.sU * (1 - h ^ 2)) / 2
def threshold : ℚ := min (q.atHeight q.hL) (q.atHeight q.hU)

def need (same : Bool) :=
  q.threshold - (if same then q.bU * (q.limit - 1 / 10) else -(q.bL / 10))

def cap (same : Bool) : ℚ := 3 / 5 - q.need same / q.aU

def face (y : ℚ) : Bool := decide (
  q.xU * q.limit + q.yU * y + 13 / 100 * q.cU ≤ 1 / 2 ∨
    (96 / 100 ≤ q.xL ∧ y ≤ 46 / 100))

def remainder (same : Bool) (y : ℚ) : ℚ :=
  (1 - q.xL ^ 2) * q.limit ^ 2 + (1 - q.yL ^ 2) * y ^ 2 + (13 / 100) ^ 2 +
  26 / 100 * q.cU * (q.xU * q.limit + q.yU * y) +
  (if same then -(2 * q.xL * q.yL * (1 / 5) * (37 / 100)) else 2 * q.xU * q.yU * q.limit * y)

def branch (same : Bool) : Bool :=
  decide (23 / 100 * q.aU ≤ q.need same) ||
    (q.face (q.cap same) && decide (q.remainder same (q.cap same) ≤ 1 / 4))

def accepts : Bool :=
  q.valid && (decide (q.limit < 1 / 5) || (q.branch true && q.branch false))

end Box

/-- Each internal node specifies the coordinate to bisect. -/
inductive Covered : Box → Prop
  | leaf (q : Box) (h : q.accepts = true) : Covered q
  | split (q : Box) (i : Char) (l : Covered (q.lower i)) (r : Covered (q.upper i)) : Covered q

def replay : ℕ → Box → List Char → Option (List Char)
  | _, _, [] => none
  | 0, q, i :: rest => if i == '.' && q.accepts then some rest else none
  | n + 1, q, i :: rest =>
    if i == '.' then
      if q.accepts then some rest else none
    else do
      let r ← replay n (q.lower i) rest
      replay n (q.upper i) r

theorem covered_of_replay {n : ℕ} {q : Box} {input rest : List Char}
    (h : replay n q input = some rest) : Covered q := by
  induction n generalizing input rest q with
  | zero =>
    cases input with
    | nil => simp [replay] at h
    | cons i tail =>
      simp only [replay] at h
      split at h
      · exact .leaf _ (Bool.and_eq_true_iff.mp (by assumption : (i == '.') && q.accepts)).2
      · cases h
  | succ n ih =>
    cases input with
    | nil => simp [replay] at h
    | cons i tail =>
      simp only [replay] at h
      split at h
      · split at h
        · exact .leaf _ (by assumption)
        · cases h
      · cases e : replay n (q.lower i) tail with
        | none => simp [e] at h
        | some r =>
          have hr : replay n (q.upper i) r = some rest := by simpa [e] using h
          exact .split _ i (ih e) (ih hr)

end SquarePacking.CubePacking.Seventeen.Orientation
