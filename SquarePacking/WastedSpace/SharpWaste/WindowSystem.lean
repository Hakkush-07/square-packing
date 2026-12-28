module

public import SquarePacking.WastedSpace.SharpWaste.TubeJacobian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A material partition with a monotone remaining cost

The walls are evaluated at material labels. A time-additive and
space-additive cost controls the change of physical width. All
partition results use a finite horizon and a strictly positive trigger.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

namespace Restart

/-- A section at each time, with the charge on the rectangle of labels [a,b]
between times s and t. The distortion assumption is needed only up to
the first trigger. -/
structure System where
  wall : ℝ → ℝ ≃o ℝ
  cost : ℝ → ℝ → ℝ → ℝ → ℝ
  U : ℝ
  B : ℝ
  finish : ℝ
  up : 0 < U
  bp : 0 < B
  nn : ∀ {a b s t}, a ≤ b → s ≤ t → 0 ≤ cost a b s t
  time : ∀ {a b s t r}, a ≤ b → s ≤ t → t ≤ r →
    cost a b s t + cost a b t r = cost a b s r
  space : ∀ {a b c s t}, a ≤ b → b ≤ c → s ≤ t →
    cost a b s t + cost b c s t = cost a c s t
  cont : ∀ {a b}, a ≤ b → ∀ s, Continuous (cost a b s)
  distortion : ∀ {a b s t}, a ≤ b → s ≤ t → cost a b s t ≤ B →
    |(wall t b - wall t a) - (wall s b - wall s a)| ≤ U / 4

/-- One live interval, with its own launch time. -/
structure Piece where
  left : ℝ
  right : ℝ
  born : ℝ

def width (D : System) (t a b : ℝ) := D.wall t b - D.wall t a

def live (D : System) (t : ℝ) (p : Piece) : Prop :=
  p.left < p.right ∧ p.born ≤ t ∧
  width D p.born p.left p.right ∈ Icc D.U (2 * D.U) ∧
  D.cost p.left p.right p.born t ≤ D.B

/-- Contiguous material intervals. The endpoints of a chain remain
unchanged when a subchain is replaced. -/
def chain : ℝ → List Piece → ℝ → Prop
  | a, [], b => a = b
  | a, p :: ps, b => a = p.left ∧ chain p.right ps b

theorem chain_append (a b : ℝ) (ps qs : List Piece) :
    chain a (ps ++ qs) b ↔ ∃ c, chain a ps c ∧ chain c qs b := by
  induction ps generalizing a with
  | nil => simp [chain]
  | cons p ps ih =>
    simp only [List.cons_append, chain, ih]
    exact ⟨fun ⟨h, c, i, j⟩ => ⟨c, ⟨h, i⟩, j⟩, fun ⟨c, ⟨h, i⟩, j⟩ => ⟨h, c, i, j⟩⟩

variable {D : System} {p : Piece} {s t : ℝ}

theorem live_width (h : live D t p) :
    width D t p.left p.right ∈ Icc (3 * D.U / 4) (9 * D.U / 4) := by
  obtain ⟨ab, st, ⟨lo, up⟩, c⟩ := h
  have var := D.distortion ab.le st c
  unfold width at *
  constructor <;> linarith [(abs_le.mp var).1, (abs_le.mp var).2]

theorem zero_cost (D : System) {a b : ℝ} (h : a ≤ b) (t : ℝ) :
    D.cost a b t t = 0 := by
  have eq := D.time h (le_refl t) (le_refl t)
  linarith

theorem launch {a b : ℝ} (t : ℝ) (h : width D t a b ∈ Icc D.U (2 * D.U)) :
    live D t ⟨a, b, t⟩ := by
  have ab : a < b := (D.wall t).lt_iff_lt.mp (sub_pos.mp (D.up.trans_le h.1))
  exact ⟨ab, le_rfl, h, (zero_cost D ab.le t).trans_le D.bp.le⟩

/-- Remaining charge counts the full future of a live interval, including
the part already spent since its launch. A reset permanently removes
the charge accumulated up to its stopping time. -/
def reserve (D : System) (ps : List Piece) :=
  (ps.map fun p => D.cost p.left p.right p.born D.finish).sum

theorem reserve_nonneg {ps : List Piece} (ht : t ≤ D.finish)
    (h : ∀ p ∈ ps, live D t p) : 0 ≤ reserve D ps := by
  apply List.sum_nonneg
  intro y hy
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
  exact D.nn (h p hp).1.le ((h p hp).2.1.trans ht)

theorem reserve_chain {a b : ℝ} {ps : List Piece} (hp : chain a ps b) (ht : t ≤ D.finish)
    (h : ∀ p ∈ ps, live D t p) (new : ∀ p ∈ ps, p.born = t) :
    a ≤ b ∧ reserve D ps = D.cost a b t D.finish := by
  induction ps generalizing a with
  | nil =>
    change a = b at hp
    subst b
    have eq := D.space (le_refl a) (le_refl a) ht
    refine ⟨le_rfl, ?_⟩
    change (0 : ℝ) = D.cost a a t D.finish
    linarith
  | cons p ps ih =>
    obtain ⟨rfl, tail⟩ := hp
    obtain ⟨le, eq⟩ := ih tail (fun q hq => h q (List.mem_cons_of_mem _ hq))
      (fun q hq => new q (List.mem_cons_of_mem _ hq))
    have first := (h p (by simp)).1.le
    refine ⟨first.trans le, ?_⟩
    change D.cost p.left p.right p.born D.finish + reserve D ps = _
    rw [new p (by simp), eq, D.space first le ht]

end Restart

end SquarePacking.WastedSpace.SharpWaste
