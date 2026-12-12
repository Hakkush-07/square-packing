module

/-! # Integer arithmetic for the oblique patch checker

This module contains the executable operations behind the geometric
reduction in Cut, Tree and Polynomial. It uses only Lean's core library.
-/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.Patch.Oblique

abbrev Coeff (n : Nat) := Fin n → Int

def cut2 (r : Bool) (p : Coeff 3) : Coeff 3 := fun i =>
  match r, i with
  | false, 0 => 4 * p 0
  | false, 1 => 4 * p 0 + 2 * p 1
  | false, 2 => p 0 + p 1 + p 2
  | true, 0 => p 0 + p 1 + p 2
  | true, 1 => 2 * p 1 + 4 * p 2
  | true, 2 => 4 * p 2

def cut4 (r : Bool) (p : Coeff 5) : Coeff 5 := fun i =>
  match r, i with
  | false, 0 => 16 * p 0
  | false, 1 => 32 * p 0 + 8 * p 1
  | false, 2 => 24 * p 0 + 12 * p 1 + 4 * p 2
  | false, 3 => 8 * p 0 + 6 * p 1 + 4 * p 2 + 2 * p 3
  | false, 4 => p 0 + p 1 + p 2 + p 3 + p 4
  | true, 0 => p 0 + p 1 + p 2 + p 3 + p 4
  | true, 1 => 2 * p 1 + 4 * p 2 + 6 * p 3 + 8 * p 4
  | true, 2 => 4 * p 2 + 12 * p 3 + 24 * p 4
  | true, 3 => 8 * p 3 + 32 * p 4
  | true, 4 => 16 * p 4

def cut8 (r : Bool) (p : Coeff 9) : Coeff 9 := fun i =>
  match r, i with
  | false, 0 => 256 * p 0
  | false, 1 => 1024 * p 0 + 128 * p 1
  | false, 2 => 1792 * p 0 + 448 * p 1 + 64 * p 2
  | false, 3 => 1792 * p 0 + 672 * p 1 + 192 * p 2 + 32 * p 3
  | false, 4 => 1120 * p 0 + 560 * p 1 + 240 * p 2 + 80 * p 3 + 16 * p 4
  | false, 5 => 448 * p 0 + 280 * p 1 + 160 * p 2 + 80 * p 3 + 32 * p 4 + 8 * p 5
  | false, 6 => 112 * p 0 + 84 * p 1 + 60 * p 2 + 40 * p 3 + 24 * p 4 + 12 * p 5 + 4 * p 6
  | false, 7 => 16 * p 0 + 14 * p 1 + 12 * p 2 + 10 * p 3 + 8 * p 4 + 6 * p 5 + 4 * p 6 + 2 * p 7
  | false, 8 => p 0 + p 1 + p 2 + p 3 + p 4 + p 5 + p 6 + p 7 + p 8
  | true, 0 => p 0 + p 1 + p 2 + p 3 + p 4 + p 5 + p 6 + p 7 + p 8
  | true, 1 => 2 * p 1 + 4 * p 2 + 6 * p 3 + 8 * p 4 + 10 * p 5 + 12 * p 6 + 14 * p 7 + 16 * p 8
  | true, 2 => 4 * p 2 + 12 * p 3 + 24 * p 4 + 40 * p 5 + 60 * p 6 + 84 * p 7 + 112 * p 8
  | true, 3 => 8 * p 3 + 32 * p 4 + 80 * p 5 + 160 * p 6 + 280 * p 7 + 448 * p 8
  | true, 4 => 16 * p 4 + 80 * p 5 + 240 * p 6 + 560 * p 7 + 1120 * p 8
  | true, 5 => 32 * p 5 + 192 * p 6 + 672 * p 7 + 1792 * p 8
  | true, 6 => 64 * p 6 + 448 * p 7 + 1792 * p 8
  | true, 7 => 128 * p 7 + 1024 * p 8
  | true, 8 => 256 * p 8

abbrev Table := Fin 5 → Fin 9 → Fin 3 → Int

abbrev Grid := Vector (Vector (Vector Int 3) 9) 5

def tableOfVector (p : Grid) : Table :=
  fun i j k => p[i.val][j.val][k.val]

inductive Axis where
  | x | y | z

def cut (a : Axis) (r : Bool) (p : Table) : Table :=
  match a with
  | .x => fun i j k => cut4 r (fun l => p l j k) i
  | .y => fun i j k => cut8 r (fun l => p i l k) j
  | .z => fun i j k => cut2 r (fun l => p i j l) k

inductive Tree where
  | leaf (a b : Nat)
  | split (axis : Axis) (l r : Tree)

def valid (p q : Table) (a b : Nat) : Bool :=
  decide (0 < a + b ∧ ∀ i j k, 0 ≤ (a : Int) * p i j k + (b : Int) * q i j k)

/-- Realize the 135 coefficients at each bisection. Without this step, evaluating a
deep leaf repeatedly expands the same cuts all the way up to the root. -/
def tabulate (p : Table) : Grid :=
  Vector.ofFn fun i => Vector.ofFn fun j => Vector.ofFn fun k => p i j k

def Tree.check : Tree → Table → Table → Bool
  | .leaf a b, p, q => valid p q a b
  | .split i l r, p, q =>
    l.check (tableOfVector (tabulate (cut i false p))) (tableOfVector (tabulate (cut i false q))) &&
      r.check (tableOfVector (tabulate (cut i true p))) (tableOfVector (tabulate (cut i true q)))

/-- Proposed Bernstein tables for a pair of signs and a bisection tree. -/
structure Input where
  lower : Table
  upper : Table
  subdivision : Tree

abbrev Powers := Nat × Nat × Nat
abbrev Terms := List (Powers × Int)

structure Poly where
  terms : Terms

namespace Poly

def insertTerm (m : Powers) (c : Int) : Terms → Terms
  | [] => if c = 0 then [] else [(m,c)]
  | (n,d)::ts => if m = n then
      if c + d = 0 then ts else (m, c + d)::ts
    else (n,d)::insertTerm m c ts

def addTerms : Terms → Terms → Terms
  | [], q => q
  | (m,c)::ts, q => insertTerm m c (addTerms ts q)

def scaleTerms (m : Powers) (c : Int) : Terms → Terms
  | [] => []
  | (n,d)::ts => ((m.1+n.1, m.2.1+n.2.1, m.2.2+n.2.2), c*d)::scaleTerms m c ts

def mulTerms : Terms → Terms → Terms
  | [], _ => []
  | (m,c)::ts, q => addTerms (scaleTerms m c q) (mulTerms ts q)

def const (n : Int) : Poly := ⟨insertTerm (0,0,0) n []⟩
def X : Poly := ⟨[((1,0,0),1)]⟩
def Y : Poly := ⟨[((0,1,0),1)]⟩
def Z : Poly := ⟨[((0,0,1),1)]⟩

instance (n : Nat) : OfNat Poly n := ⟨const n⟩
instance : Add Poly := ⟨fun p q => ⟨addTerms p.terms q.terms⟩⟩
instance : Mul Poly := ⟨fun p q => ⟨mulTerms p.terms q.terms⟩⟩
instance : Neg Poly := ⟨fun p => const (-1) * p⟩
instance : Sub Poly := ⟨fun p q => p + -q⟩

def power (p : Poly) : Nat → Poly
  | 0 => 1
  | n+1 => power p n * p

instance : Pow Poly Nat := ⟨power⟩

def matchesTable (p q : Poly) : Bool := (p - q).terms.isEmpty

def collect : {n : Nat} → (Fin n → Poly) → Poly
  | 0, _ => 0
  | n+1, f => f 0 + collect (fun i : Fin n => f i.succ)

def basisPoly {n : Nat} (i : Fin n) (p : Poly) := p^i.val * (1 - p)^(n - 1 - i.val)

def expand (t : Table) : Poly :=
  collect fun i => collect fun j => collect fun k =>
    const (t i j k) * basisPoly i X * basisPoly j Y * basisPoly k Z

end Poly

end SquarePacking.CubePacking.Seventeen.Patch.Oblique
