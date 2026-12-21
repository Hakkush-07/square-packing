module

public import SquarePacking.CubePacking.Sixteen.Seven
import Mathlib.Data.Finset.Max

/-! # Charges of the six faces, ownership and the common-curve contradiction -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Sixteen
open Seventeen

open Finset
set_option linter.concreteInstances false

/-- Counts on one face after setting aside multi-face and repeated owners.
The last four fields are the geometric exclusions needed for capacity. -/
structure Charges where
  corners : ℕ
  groups : ℕ
  arrows : ℕ
  assigned : ℕ
  edges : groups + arrows + assigned ≤ 4
  centres : assigned ≤ 1
  targets : corners + groups ≤ 4
  incident : arrows ≤ 2 * (4 - corners - groups)
  twoArrows : corners = 3 → groups = 0 → arrows = 2 → assigned = 0
  oneGroup : corners = 2 → groups = 1 → arrows = 2 → assigned = 0
  cross : corners = 2 → groups = 0 → arrows ≠ 4
  segments : corners = 2 → groups = 0 → arrows = 3 → assigned = 0

def Charges.total (c : Charges) := c.corners + c.groups + c.arrows + c.assigned

theorem Charges.capacity (c : Charges) : c.total ≤ 5 := by
  have := c.edges
  have := c.centres
  have := c.targets
  have := c.incident
  have := c.twoArrows
  have := c.oneGroup
  have := c.cross
  have := c.segments
  unfold total
  omega

open Classical in
/-- Count the face centres actually hit, including those of the repeated tile. -/
def faceHits (q : UnitCube) := univ.filter (Seventeen.onFace q)

def used (q : Tiles) := ∑ i, (faceHits (q i)).card

def repeats (q : Tiles) := ∑ i, repeated q i

def onRepeat (q : Tiles) :=
  ∑ i, if repeated q i = 0 then 0 else (faceHits (q i)).card

/-- These local data are needed only for four or five misses. In that range
at most one tile can repeat, and it can own at most two midpoints. -/
structure Census (q : Tiles) where
  c : Face → Charges
  central : ℕ
  pairs : ℕ
  corners : (∑ f, (c f).corners) + 3 * central = 3 * (misses q).card
  edges : (∑ f, ((c f).arrows + (c f).groups)) +
    2 * ((∑ f, (c f).assigned) + pairs + repeats q + (misses q).card) = 32
  centres : (∑ f, (c f).assigned) + 2 * pairs + 3 * central + onRepeat q ≤ used q
  common : repeats q = 1 → onRepeat q = 0 → ∃ f, (c f).total ≤ 4

variable {q : Tiles}

theorem Position.face_budget (P : Position q) : used q ≤ 6 := by
  classical
  exact mark_budget P.apart (fun i => faceHits (q i)) facePoint fun _ _ h => (mem_filter.mp h).2

theorem Census.bounds (C : Census q) :
    32 + (misses q).card + onRepeat q ≤ (∑ f, (C.c f).total) + 2 * repeats q + used q ∧
    (∑ f, (C.c f).total) ≤ 30 := by
  constructor
  · have h₁ := C.corners
    have h₂ := C.edges
    have h₃ := C.centres
    simp only [Charges.total, sum_add_distrib] at h₂ ⊢
    omega
  · apply (sum_le_card_nsmul _ _ 5 (fun i _ => (C.c i).capacity)).trans
    decide

theorem Census.saturated (P : Position q) (C : Census q) (h : (misses q).card = 5)
    (b : Budgets q) : repeats q = 1 ∧ onRepeat q ≤ 1 ∧ used q = 6 := by
  obtain ⟨lo, hi⟩ := C.bounds
  have bd := P.face_budget
  have edge : 16 + repeats q ≤ 12 + (misses q).card := b.edges
  have one : repeats q = 1 := by omega
  by_cases hb : onRepeat q = 0
  · obtain ⟨f, hf⟩ := C.common one hb
    have strict : (∑ g, (C.c g).total) < ∑ _ : Face, (5 : ℕ) :=
      sum_lt_sum (fun g _ => (C.c g).capacity) ⟨f, mem_univ _, by omega⟩
    change (∑ g, (C.c g).total) < 30 at strict
    omega
  omega

theorem Census.four (P : Position q) (C : Census q) (h : (misses q).card = 4)
    (b : Budgets q) : repeats q = 0 ∧ used q = 6 ∧ ∀ f, (C.c f).total = 5 := by
  obtain ⟨lo, hi⟩ := C.bounds
  have bd := P.face_budget
  have edge : 16 + repeats q ≤ 12 + (misses q).card := b.edges
  refine ⟨by omega, by omega, fun f => ?_⟩
  by_contra hn
  have strict : (∑ g, (C.c g).total) < ∑ _ : Face, (5 : ℕ) :=
    sum_lt_sum (fun g _ => (C.c g).capacity)
      ⟨f, mem_univ _, lt_of_le_of_ne (C.c f).capacity hn⟩
  change (∑ g, (C.c g).total) < 30 at strict
  omega

/-- The arcs can be chosen independently by different tiles. At a least
parameter the outgoing point belongs to both tiles, even in a tie. -/
theorem no_cycle (P : Position q) (I : Finset (Fin 16)) (ne : I.Nonempty)
    (next : Fin 16 → Fin 16) (closed : ∀ i ∈ I, next i ∈ I ∧ i ≠ next i)
    (outgoing incoming : Fin 16 → ℝ → Point3)
    (join : ∀ i ∈ I, ∀ t ∈ Set.Icc (0 : ℝ) (13 / 50), outgoing i t = incoming (next i) t)
    (arc : ∀ i ∈ I, ∃ t ∈ Set.Icc (0 : ℝ) (13 / 50), outgoing i t ∈ (q i).closedTile ∧
      ∀ u ∈ Set.Icc (0 : ℝ) t, incoming i u ∈ (q i).closedTile) : False := by
  choose! t bound leaves enters using arc
  obtain ⟨i, hi, hmin⟩ := exists_min_image I t ne
  obtain ⟨hj, hne⟩ := closed i hi
  have h := leaves i hi
  rw [join i hi _ (bound i hi)] at h
  exact hne (P.unique h (enters _ hj _ ⟨(bound i hi).1, hmin _ hj⟩))


end SquarePacking.CubePacking.Sixteen
