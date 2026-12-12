module

public import SquarePacking.Piercing.Planar.Periodic.Faces.Representatives
public import SquarePacking.Piercing.Planar.Periodic.Finite

/-! # Pairing opposite sides of the periodic faces

Keep the period shift as well as the reverse incidence. This puts both
triangles in the same coordinates, even at the seam of the cell.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing.Planar

open HypercubePacking MeasureTheory

abbrev Dart (P : PeriodicCover 2) := FaceIndex P × Fin 3

namespace PeriodFaces
variable {P : PeriodicCover 2} (D : PeriodFaces P) (hw : Wide P)

def tail (e : Dart P) := D.v e.1 e.2

def head (e : Dart P) := D.v e.1 (e.2 + 1)

def tip (e : Dart P) := D.v e.1 (e.2 + 2)

theorem tri (e : Dart P) : DTriangle P (D.tail e) (D.head e) (D.tip e) :=
  D.atEdge _ _

theorem same_dart {e f : Dart P} {u t : P.periods}
    (h : D.tail e + u.val = D.tail f + t.val) (k : D.head e + u.val = D.head f + t.val) :
    e = f ∧ u = t := by
  obtain ⟨a, b, d⟩ := D.unique h k
  exact ⟨Prod.ext a b, d⟩

include hw in
theorem mate (e : Dart P) :
    ∃ f : Dart P, ∃ u : P.periods, D.tail f + u.val = D.head e ∧ D.head f + u.val = D.tail e := by
  obtain ⟨_, h⟩ := (D.tri e).opposite hw
  obtain ⟨i, j, u, h₁, h₂⟩ := D.complete h
  exact ⟨(i,j), u, h₁, h₂⟩

def back (e : Dart P) : Dart P := (D.mate hw e).choose

def offset (e : Dart P) : P.periods := (D.mate hw e).choose_spec.choose

theorem back_tail (e : Dart P) : D.tail (D.back hw e) + (D.offset hw e).val = D.head e :=
  (D.mate hw e).choose_spec.choose_spec.1

theorem back_head (e : Dart P) : D.head (D.back hw e) + (D.offset hw e).val = D.tail e :=
  (D.mate hw e).choose_spec.choose_spec.2

theorem back_back (e : Dart P) : D.back hw (D.back hw e) = e := by
  apply (D.same_dart (u := D.offset hw (D.back hw e)) (t := -D.offset hw e) _ _).1
  · rw [D.back_tail, AddSubgroup.coe_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, D.back_head]
  · rw [D.back_head, AddSubgroup.coe_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, D.back_tail]

def opposite : Equiv.Perm (Dart P) where
  toFun := D.back hw
  invFun := D.back hw
  left_inv := D.back_back hw
  right_inv := D.back_back hw

theorem across (e : Dart P) :
    DTriangle P (D.head e) (D.tail e) (D.tip (D.back hw e) + (D.offset hw e).val) := by
  have h := (D.tri (D.back hw e)).shift (D.offset hw e)
  rwa [D.back_tail, D.back_head] at h

/-- Only this direction of the area bound is needed for the score sum. -/
def AreaBound : Prop :=
  ∑ i, area (D.v i) ≤ (volume P.cell).toReal

open Classical in
/-- Euler's inequality in the original counterclockwise order. -/
def EulerBound : Prop :=
  ∀ q : UnitCube 2,
    let hit := selected P q
    2 + (∑ i, ∑ j, if hit (D.v i j) ∧ hit (D.v i (j + 1)) then 1 else 0) ≤
      2 * (∑ a : ↥P.marks, if hit a.val then 1 else 0) +
      2 * (∑ i, if ∀ j, hit (D.v i j) then 1 else 0 : ℕ)

end PeriodFaces
end SquarePacking.Piercing.Planar
