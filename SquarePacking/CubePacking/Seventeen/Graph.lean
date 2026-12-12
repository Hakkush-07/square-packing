module

public import SquarePacking.CubePacking.Seventeen.Resolution
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Push

/-! # The signed cube graph and its rule language

Vertices use three sign bits in x, y, z order. A face fixes one sign. An edge
deletes its variable bit and retains the other two. An oriented end is the
pair (vertex, direction). -/

@[expose] public section

namespace SquarePacking.CubePacking.Seventeen

abbrev Vertex := Fin 8
abbrev Direction := Fin 3
abbrev Edge := Fin 12
abbrev Face := Fin 6

def other (v : Vertex) (i : Direction) : Vertex := Fin.ofNat 8 (v.val ^^^ 2 ^ i.val)

def side (v : Vertex) (i : Direction) : Face :=
  Fin.ofNat 6 (2 * i.val + v.val / 2 ^ i.val % 2)

def edge (v : Vertex) (i : Direction) : Edge :=
  let d := 2 ^ i.val
  Fin.ofNat 12 (4 * i.val + v.val % d + d * (v.val / (2 * d)))

def third (i j : Direction) : Direction := Fin.ofNat 3 (3 - i.val - j.val)

theorem edge_other : ∀ v i, edge (other v i) i = edge v i := by decide +kernel

theorem edges_distinct : ∀ v i w j, edge v i = edge w j ↔ i = j ∧ (v = w ∨ other v i = w) := by
  decide +kernel

/-- Atoms in the edge assignment argument. The last two locate the
one possible extra light mark in the six-tile case. -/
inductive Atom where
  | central
  | hasTriple
  | available (v : Vertex)
  | arrow (v : Vertex) (i : Direction)
  | triple (v : Vertex) (i : Direction)
  | directed (e : Edge)
  | multiple (e : Edge)
  | used (f : Face)
  | owns (e : Edge) (f : Face)
  | assigned (e : Edge) (f : Face)
  | protects (v : Vertex) (i : Direction)
  | blocked (v : Vertex) (i : Direction)
  | shape (m : Fin 128)
  | extraEdge (e : Edge)
  | extraFace (f : Face)
  deriving DecidableEq

namespace Atom

def key : Atom → ℕ
  | central => 0
  | hasTriple => 1
  | available v => 2 + v.val
  | arrow v i => 10 + v.val * 3 + i.val
  | triple v i => 34 + v.val * 3 + i.val
  | directed e => 58 + e.val
  | multiple e => 70 + e.val
  | used f => 82 + f.val
  | owns e f => 88 + e.val * 6 + f.val
  | assigned e f => 160 + e.val * 6 + f.val
  | protects v i => 232 + v.val * 3 + i.val
  | blocked v i => 256 + v.val * 3 + i.val
  | extraEdge e => 280 + e.val
  | extraFace f => 292 + f.val
  | shape m => 298 + m.val

def read (n : ℕ) : Atom :=
  if n < 1 then central else if n < 2 then hasTriple else
  if n < 10 then available (.ofNat 8 (n - 2)) else
  if n < 34 then arrow (.ofNat 8 ((n - 10) / 3)) (.ofNat 3 (n - 10)) else
  if n < 58 then triple (.ofNat 8 ((n - 34) / 3)) (.ofNat 3 (n - 34)) else
  if n < 70 then directed (.ofNat 12 (n - 58)) else
  if n < 82 then multiple (.ofNat 12 (n - 70)) else
  if n < 88 then used (.ofNat 6 (n - 82)) else
  if n < 160 then owns (.ofNat 12 ((n - 88) / 6)) (.ofNat 6 (n - 88)) else
  if n < 232 then assigned (.ofNat 12 ((n - 160) / 6)) (.ofNat 6 (n - 160)) else
  if n < 256 then protects (.ofNat 8 ((n - 232) / 3)) (.ofNat 3 (n - 232)) else
  if n < 280 then blocked (.ofNat 8 ((n - 256) / 3)) (.ofNat 3 (n - 256)) else
  if n < 292 then extraEdge (.ofNat 12 (n - 280)) else
  if n < 298 then extraFace (.ofNat 6 (n - 292)) else shape (.ofNat 128 (n - 298))

private theorem read_key (a : Atom) : read a.key = a := by
  cases a <;> decide +revert +kernel

def interpret (w : Atom → Prop) (i : ℕ) := w (read i)

@[simp] theorem interpret_key (w : Atom → Prop) (a : Atom) :
    interpret w a.key = w a := by simp [interpret, read_key]

end Atom

/-- An implication from a conjunction to a disjunction. -/
structure Rule where
  need : List Atom
  give : List Atom

def Rule.Valid (w : Atom → Prop) (r : Rule) :=
  (∀ a ∈ r.need, w a) → ∃ a ∈ r.give, w a

def Valid (w : Atom → Prop) (rules : List Rule) := ∀ r ∈ rules, r.Valid w

def bits (s : ℕ) (l : List Atom) : ℕ :=
  l.foldr (fun a n => 2 ^ (2 * a.key + s) ||| n) 0

def Rule.encode (r : Rule) := bits 1 r.need ||| bits 0 r.give

private theorem mem_bits {a : Atom} {l : List Atom} (s : ℕ) (ha : a ∈ l) :
    (bits s l).testBit (2 * a.key + s) = true := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [bits, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow]
    rcases List.mem_cons.mp ha with rfl | h
    · exact .inl (by simp)
    · exact .inr (ih h)

theorem Valid.models {w : Atom → Prop} {rules : List Rule} (h : Valid w rules) :
    Resolution.Models (Atom.interpret w) (rules.map Rule.encode) := by
  intro c hc
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
  by_cases hn : ∀ a ∈ r.need, w a
  · obtain ⟨a, ha, hw⟩ := h r hr hn
    refine ⟨2 * a.key + 0, ?_, ?_⟩
    · rw [Rule.encode, Nat.testBit_or, mem_bits 0 ha, Bool.or_true]
    · simp [Resolution.literal, hw]
  · push Not at hn
    obtain ⟨a, ha, hw⟩ := hn
    refine ⟨2 * a.key + 1, ?_, ?_⟩
    · rw [Rule.encode, Nat.testBit_or, mem_bits 1 ha, Bool.true_or]
    · have he : (2 * a.key + 1) / 2 = a.key := by omega
      simp [Resolution.literal, he, hw]

end SquarePacking.CubePacking.Seventeen
