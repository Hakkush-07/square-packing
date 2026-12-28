module

public import SquarePacking.WastedSpace.SharpWaste.Charging.GapClearance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A trimmed point determines its direction and its two tiles

A perpendicular contact would put two centers too close in
both coordinates. The same argument identifies each tile in
two contacts with the same normal.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {tile : ι → UnitSquare} {p : Point} {η : ℝ} {i j k l : ι}

theorem InteriorGap.unique (hd : Pairwise fun i j =>
    Disjoint (tile i).openTile (tile j).openTile)
    (D : InteriorGap (tile i) (tile j) η p) (E : InteriorGap (tile k) (tile l) η p) :
    i = k ∧ j = l := by
  have pe := D.pos
  have sm := D.small
  constructor
  · by_contra ne
    apply (tile_separation D.lower E.lower (hd ne)).elim
    · exact fun h => h.not_gt (abs_lt.mpr (by
      constructor <;> linarith [abs_le.mp D.xa, abs_le.mp E.xa]))
    exact fun h => h.not_gt (abs_lt.mpr (by
      constructor <;> linarith [abs_le.mp D.ya, abs_le.mp E.ya]))
  by_contra ne
  apply (tile_separation D.upper E.upper (hd ne)).elim
  · exact fun h => h.not_gt (abs_lt.mpr (by
    constructor <;> linarith [abs_le.mp D.xb, abs_le.mp E.xb]))
  exact fun h => h.not_gt (abs_lt.mpr (by
    constructor <;> linarith [abs_le.mp D.yb, abs_le.mp E.yb]))

theorem inclination_swap (q : UnitSquare) : q.swapAxes.inclination = q.inclination := by
  rw [UnitSquare.inclination_eq_orientationDist, UnitSquare.inclination_eq_orientationDist]
  simp [orientationDist, orientation, UnitSquare.swapAxes]

theorem InteriorGap.perpendicular (hd : Pairwise fun i j =>
    Disjoint (tile i).openTile (tile j).openTile)
    (D : InteriorGap (tile i) (tile j) η p)
    (E : InteriorGap (tile k).swapAxes (tile l).swapAxes η p.swap) : False := by
  have pe := D.pos
  have x : |p.2 - (tile k).center.2| ≤ 1 / 2 - η := E.xa
  have y : |p.1 - (tile k).center.1 - 1 / 2| ≤ η / 8 := E.ya
  have ne : i ≠ k := by
    rintro rfl
    linarith [abs_le.mp D.xa, abs_le.mp y]
  have tilt := E.lower
  rw [inclination_swap] at tilt
  apply (tile_separation D.lower tilt (hd ne)).elim
  · exact fun h => h.not_gt (abs_lt.mpr (by
    constructor <;> linarith [abs_le.mp D.xa, abs_le.mp y]))
  exact fun h => h.not_gt (abs_lt.mpr (by
    constructor <;> linarith [abs_le.mp D.ya, abs_le.mp x]))

structure Contact (ι : Type*) where
  normal : TransportDirection
  lower : ι
  upper : ι

def Contact.contains (K : Contact ι) (tile : ι → UnitSquare) (η : ℝ) (p : Point) :=
  InteriorGap (K.normal.sectionTile (tile K.lower)) (K.normal.sectionTile (tile K.upper)) η
    (K.normal.physical.symm p)

theorem Contact.unique {K L : Contact ι} (hd : Pairwise fun i j =>
    Disjoint (tile i).openTile (tile j).openTile)
    (first : K.contains tile η p) (second : L.contains tile η p) : K = L := by
  have dis (d : TransportDirection) : Pairwise fun i j =>
      Disjoint (d.sectionTile (tile i)).openTile (d.sectionTile (tile j)).openTile := by
    intro i j ne
    rw [d.openTile_sectionTile, d.openTile_sectionTile]
    exact (hd ne).preimage _
  rcases K with ⟨d, i, j⟩
  rcases L with ⟨e, k, l⟩
  cases d <;> cases e
  · obtain ⟨rfl, rfl⟩ := InteriorGap.unique (dis .vertical) (i := i) (j := j) (k := k)
      (l := l) (p := p) (η := η) first second
    rfl
  · exact (InteriorGap.perpendicular (dis .vertical) (i := i) (j := j) (k := k)
      (l := l) (p := p) (η := η) first second).elim
  · exact (InteriorGap.perpendicular (dis .vertical) (i := k) (j := l) (k := i)
      (l := j) (p := p) (η := η) second first).elim
  obtain ⟨rfl, rfl⟩ := InteriorGap.unique (dis .horizontal) (i := i) (j := j) (k := k)
    (l := l) (p := p.swap) (η := η) first second
  rfl

end SquarePacking.WastedSpace.SharpWaste.Charging
