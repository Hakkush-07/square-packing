module

public import SquarePacking.CubePacking.Sixteen.Assignments
public import SquarePacking.CubePacking.Sixteen.Ownership

/-! # From the actual face counts to the common-face enumeration -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Sixteen
open Seventeen

open Finset

variable {q : Tiles}

theorem Owners.position (o : Sixteen.Owners q) : Position q :=
  ⟨o.clearance, o.apart, o.generic⟩

private theorem Owners.has_two (o : Sixteen.Owners q) {f} (h : o.face f = o.mid 7) :
    2 ≤ (mids (q (o.mid 7))).card := by
  have hit := o.threeMarks h
  have ne := (edge_injective o.view).ne (by decide : edgeLabel 7 ≠ edgeLabel 10)
  have sub : ({edgeAt o.view (edgeLabel 7), edgeAt o.view (edgeLabel 10)} : Finset Edge) ⊆
      mids (q (o.mid 7)) :=
    insert_subset (mem_mids.mpr hit.first) (singleton_subset_iff.mpr (mem_mids.mpr hit.second))
  simpa [ne] using card_le_card sub

theorem Owners.positive (o : Sixteen.Owners q) {f} (h : o.face f = o.mid 7) :
    1 ≤ onRepeat q :=
  repeat_positive (f := faceAt o.view f) (o.has_two h) (o.threeMarks h).centre

def Balanced.book (B : Balanced q) := B.counts.census B.allocation

/-- An assigned tile has a single midpoint. Hence no assignment
can contribute to a face whose centre is in the repeated tile. -/
theorem Balanced.no_assignment (B : Balanced q) (o : Sixteen.Owners q) {f}
    (h : o.face f = o.mid 7) : (B.book.c (faceAt o.view f)).assigned = 0 := by
  change (B.counts.c _).assigned = 0
  rw [B.counts.assigned]
  apply sum_eq_zero
  intro i _
  have hold := B.allocation i
  cases eq : B.role i <;> rw [eq] at hold <;> simp only [Role.assignment]
  case assigned e g =>
    split
    · rename_i same
      have owns := hold.2.2.1.1
      have id : ∀ u, faceAt front u = u := by decide +kernel
      rw [id, ← same] at owns
      have label := ((o.face_mem i f).mp owns).trans h
      have count := o.has_two h
      rw [← label, hold.1, card_singleton] at count
      omega
    · rfl

/-- A labelling of the actual allocation in the view chosen for D.
The single-face checks use exactly the assignments in the bit masks.
The budget and all six charge tests are derived below. -/
structure Reading (o : Sixteen.Owners q) (B : Balanced q) (c : Choices) : Prop where
  central : c.central = B.book.central
  pairs : c.pairCount = B.book.pairs
  groups : c.grouped.length = ∑ i, (B.role i).grouped
  assignedCount : c.assigned.length = ∑ f, (B.book.c f).assigned
  bothCount : 2 * c.contributors.length =
    ∑ f, ((B.book.c f).arrows + (B.book.c f).groups)
  labels : ∀ f : Face, baseCharge c.free c.contributors f.val +
    (B.book.c (faceAt o.view f)).assigned = (B.book.c (faceAt o.view f)).total
  corners : c.free ∈ cornerChoices c.central
  contributors : c.contributors.Sublist (singleEdges.filter (touches · c.free))
  assigned : c.assigned ∈ faceChoices c.free c.contributors
  paired : c.paired ∈ pairChoices (remainingFaces c.free c.contributors) c.pairCount
  centre : centreOK c.central (remainingFaces c.free c.contributors) c.paired = true
  grouped : c.grouped.Sublist c.contributors
  targets : c.targets ∈ assignments (fun e => (ends e).filter c.free.contains) c.grouped
  directions : arrowsOK c.free c.contributors c.grouped c.targets = true
  realized : Realizes o c.row

theorem Reading.legal {o : Sixteen.Owners q} {B : Balanced q} {c : Choices} (r : Reading o B c)
    (b : Budgets q) (five : (misses q).card = 5) (first : o.face 1 = o.mid 7) : c.Legal := by
  have pos := o.positive first
  have full := B.book.full o.position five b pos
  obtain ⟨one, _, six⟩ := B.book.saturated o.position five b
  have h := B.book.centres
  have e := B.book.edges
  have co := B.book.corners
  have cap := B.book.bounds.2
  simp only [Charges.total, sum_add_distrib] at cap
  have both := r.bothCount
  rw [sum_add_distrib] at both
  have sum := r.assignedCount
  have central := r.central
  have pairs := r.pairs
  have groups := r.groups
  have spare := B.spare
  change c.pairCount = ∑ i, (B.role i).pair at pairs
  have pairEq := r.pairs
  refine ⟨by omega, ?_, by omega, by omega, r.corners, r.contributors, ?_, ?_,
    r.assigned, r.paired, r.centre, by omega, r.grouped, r.targets, r.directions⟩
  · rw [← r.bothCount] at e
    omega
  · intro f hf
    let g : Face := ⟨f, List.mem_range.mp hf⟩
    have eq := r.labels g
    rw [full] at eq
    have := (B.book.c (faceAt o.view g)).centres
    change baseCharge c.free c.contributors g.val = 4 ∨
      baseCharge c.free c.contributors g.val = 5
    omega
  · have eq := r.labels 1
    rw [B.no_assignment o first, full, add_zero] at eq
    exact eq

end SquarePacking.CubePacking.Sixteen
