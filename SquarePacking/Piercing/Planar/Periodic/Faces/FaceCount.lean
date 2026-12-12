module

public import SquarePacking.Piercing.Planar.Periodic.Faces.Representatives
public import SquarePacking.Piercing.Planar.Periodic.Faces.Star

/-! # Two faces per mark in a square period

At the lexicographic middle vertex a triangle contains the upward
or the downward vertical ray in the half-open convention of Sectors.
The two rays therefore index precisely the desired triangles.
-/

@[expose] public section
namespace SquarePacking.Piercing.Planar

open HypercubePacking

variable {P : PeriodicCover 2} {x : Point 2}

theorem middlePairs_card (hw : Wide P) (hx : x ∈ marked P) :
    Nat.card (middlePairs P x) = 2 := by
  let S := {y : linkSites P x // Middle x y.val (linkPerm hw x y).val}
  let f (y : S) : ↥(middlePairs P x) :=
    ⟨(y.val.val, (linkPerm hw x y.val).val), linkPerm_face hw x _, y.property⟩
  have bij : Function.Bijective f := by
    constructor
    · intro y z h
      exact Subtype.ext (Subtype.ext (congrArg (fun a : ↥(middlePairs P x) => a.val.1) h))
    · rintro ⟨⟨a,b⟩, t, m⟩
      let y : linkSites P x := ⟨a, b, t⟩
      have hz : (linkPerm hw x y).val = b := (linkPerm_face hw x y).unique t
      exact ⟨⟨y, by rw [hz]; exact m⟩, Subtype.ext (Prod.ext rfl hz)⟩
  exact (Nat.card_congr (Equiv.ofBijective f bij)).symm.trans (link_count hw hx)

theorem period_faces {r : ℝ} (hr : 4 < r) (hp : P.GridCell r) : Nonempty (PeriodFaces P) :=
  PeriodFaces.of_count (grid_rep_unique (by linarith : 0 < r) hp)
    (fun _ hx => middlePairs_card (wide_of_grid hr hp) hx)

end SquarePacking.Piercing.Planar
