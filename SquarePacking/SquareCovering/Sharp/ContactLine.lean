module

public import SquarePacking.SquareCovering.Sharp.JointOverlap
public import SquarePacking.WastedSpace.SharpWaste.Charging.Active
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # On an interior normal line the completed cover has one or two tiles -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ η ρ κ τ e M x y : ℝ}
    {d : TransportDirection} {p : Point} {i j : BoardIndex n} {α : Type*}
    {W : Windows α} {G : Family (complete t L) η}

/-- Include the edges of the tiles, since an owner can lie on an edge. -/
def meetLine (t : Fin n → UnitSquare) (L : ℝ) (d : TransportDirection) (p : Point)
    (x : ℝ) (i : BoardIndex n) :=
  ∃ y, |y - p.2| ≤ 1 / 100 ∧ d.physical (x, y) ∈ (complete t L i).closedTile

theorem meetLine.near (hi : meetLine t L d p x i) (hx : x ∈ side p.1) :
    (disk (d.physical p) 1 ∩ (complete t L i).closedTile).Nonempty := by
  obtain ⟨y,h,m⟩ := hi
  exact ⟨_,side_near hx (show y ∈ side p.2 from
    ⟨by linarith [abs_le.mp h], by linarith [abs_le.mp h]⟩) d, m⟩

theorem meetLine.tilt (hi : meetLine t L d p x i) (hx : x ∈ side p.1)
    (q : Quiet t L d p η) : (complete t L i).inclination ≤ η / 64 := by
  obtain ⟨y,h,m⟩ := hi
  apply q.flat i (x,y)
  · exact mem_box_iff.mpr ⟨abs_le.mpr (by constructor <;> dsimp <;> linarith [hx.1,hx.2]),
      h.trans (by norm_num)⟩
  rwa [TransportDirection.closedTile_sectionTile]

theorem cover_extent {a : UnitSquare} {h : ℝ} (tilt : a.inclination ≤ h)
    (hit : d.physical (x, y) ∈ a.closedTile) :
    |x - (d.sectionTile a).center.1| ≤ 1 / 2 + h ∧
      |y - (d.sectionTile a).center.2| ≤ 1 / 2 + h := by
  apply tile_extent ((section_inclination d _).trans tilt) (p := (x,y))
  rwa [TransportDirection.closedTile_sectionTile]

structure InsideLine (t : Fin n → UnitSquare) (L : ℝ) (d : TransportDirection)
    (p : Point) (ρ η x : ℝ) : Prop where
  pos : 0 < η
  small : η ≤ 1 / 100
  trim : 8 * η ≤ ρ
  hl : 0 ≤ L
  side : x ∈ WastedSpace.SharpWaste.Charging.side p.1
  quiet : Quiet t L d p η
  core : ∀ i, meetLine t L d p x i → |x - transverse (complete t L) d 1 i| ≤ 1 / 2 - ρ

namespace InsideLine

variable (N : InsideLine t L d p ρ η x)
include N

theorem reach (hi : meetLine t L d p x i) :
    |level (complete t L) d i - p.2| ≤ 51 / 100 + η / 64 := by
  have tilt := hi.tilt N.side N.quiet
  obtain ⟨y,hy,m⟩ := hi
  have u := (cover_extent tilt m).2
  rw [level_center] at u
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp hy, abs_le.mp u])

theorem separate (hi : meetLine t L d p x i) (hj : meetLine t L d p x j) (ne : i ≠ j) :
    1 - η / 16 ≤ |level (complete t L) d j - level (complete t L) d i| := by
  have hr := N.trim
  have pe := N.pos
  have hx := N.side
  have near : (d.sectionTile (complete t L i)).center ∈ box p 4 := by
    rw [mem_box_iff, transverse_center, level_center]
    refine ⟨abs_le.mpr ?_, (N.reach hi).trans (by linarith [N.small])⟩
    constructor <;> linarith [hx.1,hx.2,abs_le.mp (N.core i hi)]
  have sep := N.quiet.separation N.hl pe ne (hi.tilt hx N.quiet) (hj.tilt hx N.quiet) near
  simp only [transverse_center, level_center] at sep
  apply sep.resolve_left
  exact not_le.mpr (abs_lt.mpr (by
    constructor <;> linarith [abs_le.mp (N.core i hi),abs_le.mp (N.core j hj)]))

theorem ordered (hi : meetLine t L d p x i) (hj : meetLine t L d p x j)
    (lt : level (complete t L) d i < level (complete t L) d j) :
    1 - η / 16 ≤ level (complete t L) d j - level (complete t L) d i ∧
    |p.2 - level (complete t L) d i - 1 / 2| ≤ 3 / 200 ∧
    ∀ k, meetLine t L d p x k → k = i ∨ k = j := by
  have u := N.separate hi hj (by rintro rfl; exact lt.ne rfl)
  rw [abs_of_pos (sub_pos.mpr lt)] at u
  have a := abs_le.mp (N.reach hi)
  have b := abs_le.mp (N.reach hj)
  have sm := N.small
  refine ⟨u, abs_le.mpr (by constructor <;> linarith), ?_⟩
  intro k hk
  by_contra! e
  have l := abs_le.mp (N.reach hk)
  rcases le_abs.mp (N.separate hk hi e.1) with v | v <;>
    rcases le_abs.mp (N.separate hk hj e.2) with r | r <;> linarith

/-- There cannot be space between both projected tile intervals at the
midpoint. In the covering case no vacant line term is needed. -/
theorem pitch (c : Covers t (rect L L)) (hi : meetLine t L d p x i)
    (hj : meetLine t L d p x j) (lt : level (complete t L) d i < level (complete t L) d j) :
    |level (complete t L) d j - level (complete t L) d i - 1| ≤ η / 16 := by
  obtain ⟨lo, _, only⟩ := N.ordered hi hj lt
  refine abs_le.mpr ⟨by linarith, ?_⟩
  by_contra! bad
  let u := (level (complete t L) d i + level (complete t L) d j) / 2
  have near : |u - p.2| ≤ 1 / 100 := by
    unfold u
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp (N.reach hi), abs_le.mp (N.reach hj), N.pos]
  obtain ⟨k, hit⟩ := completed_cover c N.hl (d.physical (x, u))
  have h : meetLine t L d p x k := ⟨u, near, hit⟩
  have e := (cover_extent (h.tilt N.side N.quiet) hit).2
  rw [level_center] at e
  unfold u at e
  rcases only k h with rfl | rfl <;> linarith [N.pos, abs_le.mp e]

theorem alternatives :
    (∀ i, meetLine t L d p x i → ∀ j, meetLine t L d p x j → i = j) ∨
    ∃ i j, meetLine t L d p x i ∧ meetLine t L d p x j ∧
      level (complete t L) d i < level (complete t L) d j := by
  by_cases one : ∀ i, meetLine t L d p x i → ∀ j, meetLine t L d p x j → i = j
  · exact Or.inl one
  push Not at one
  obtain ⟨i,hi,j,hj,ne⟩ := one
  rcases le_abs.mp (N.separate hi hj ne) with l | l
  · exact Or.inr ⟨i,j,hi,hj,by linarith [N.small]⟩
  exact Or.inr ⟨j,i,hj,hi,by linarith [N.small]⟩

end InsideLine

end SquarePacking.SquareCovering.Sharp
