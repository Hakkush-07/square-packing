module

/-! # Integer interval expressions for the two-face orientation check

The evaluator and the soundness proof share the same syntax trees.
Only Lean core is needed to execute them.
-/

@[expose] public section

namespace SquarePacking.CubePacking.Dichotomy

structure Interval where
  lo : Int
  hi : Int
deriving Repr

namespace Interval

def point (n : Int) : Interval := ⟨n, n⟩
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

end Interval

inductive Variable where
  | a | b | c | scale | capacity | radius
deriving Repr

inductive Polynomial where
  | var (v : Variable)
  | number (n : Nat)
  | add (x y : Polynomial)
  | sub (x y : Polynomial)
  | mul (x y : Polynomial)
  | maximum (x y : Polynomial)

namespace Polynomial

instance : Add Polynomial := ⟨add⟩
instance : Sub Polynomial := ⟨sub⟩
instance : Mul Polynomial := ⟨mul⟩
instance (n : Nat) : OfNat Polynomial n := ⟨number n⟩

def bounds (v : Variable → Interval) : Polynomial → Interval
  | var i => v i
  | number n => Interval.point n
  | add x y => (bounds v x).add (bounds v y)
  | sub x y => (bounds v x).sub (bounds v y)
  | mul x y => (bounds v x).mul (bounds v y)
  | maximum x y => (bounds v x).maximum (bounds v y)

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

end Test

def inputs {α : Type _} (a b c d k r : α) : Variable → α
  | .a => a
  | .b => b
  | .c => c
  | .scale => d
  | .capacity => k
  | .radius => r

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
