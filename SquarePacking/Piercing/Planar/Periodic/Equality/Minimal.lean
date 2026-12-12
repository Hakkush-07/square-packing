module

public import SquarePacking.Piercing.Planar.Periodic.Faces.FaceCount

/-! # One representative per orbit at optimal density

If two members of the motif differ by a period, removing either of
them leaves every translate covered and strictly reduces the cost.
-/

@[expose] public section
namespace SquarePacking.Piercing.Planar

open HypercubePacking MeasureTheory

variable {P : PeriodicCover 2}

theorem optimal_reps (h : P.cost = density 2) {a b : ↥P.marks} {u v : P.periods}
    (eq : a.val + u.val = b.val + v.val) : a = b ∧ u = v := by
  classical
  by_cases ab : a = b
  · subst b
    exact ⟨rfl, Subtype.ext (add_left_cancel eq)⟩
  have ne : b.val ≠ a.val := fun e => ab (Subtype.ext e.symm)
  have hit (q : UnitCube 2) :
      ∃ p ∈ P.marks.erase a.val, ∃ t : P.periods, p + t.val ∈ q.closedTile := by
    obtain ⟨p, hp, t, ht⟩ := P.hit q
    by_cases pa : p = a.val
    · subst p
      refine ⟨b, Finset.mem_erase.mpr ⟨ne, b.property⟩, v + (t - u), ?_⟩
      rwa [AddSubgroup.coe_add, AddSubgroup.coe_sub, ← add_assoc, ← eq, add_assoc,
        add_sub_cancel]
    exact ⟨p, Finset.mem_erase.mpr ⟨pa,hp⟩, t, ht⟩
  let Q : PeriodicCover 2 := {P with marks := P.marks.erase a.val, hit := hit}
  have lt : Q.cost < P.cost := by
    have card : (P.marks.erase a.val).card < P.marks.card :=
      Finset.card_erase_lt_of_mem a.property
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr card)
      (ENNReal.toReal_pos P.positive.ne' P.finite.ne)
  exact (lt.not_ge (h.trans_le (density_le_periodic Q))).elim

theorem optimal_period_faces (hw : Wide P) (h : P.cost = density 2) :
    Nonempty (PeriodFaces P) :=
  PeriodFaces.of_count (optimal_reps h) (fun _ hx => middlePairs_card hw hx)

end SquarePacking.Piercing.Planar
