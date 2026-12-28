module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Accuracy
public import SquarePacking.WastedSpace.SharpWaste.Charging.Endpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Geometry of a normal line inside the kernel

Remove a transverse strip of width ρ on each side of a lateral edge.
Along every remaining line at most two tiles meet the small interval.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {tile : ι → UnitSquare} {d : TransportDirection}
    {p : Point} {x y ρ η : ℝ} {i j : ι}

def side (a : ℝ) := Icc (a - 1 / 50) (a + 1 / 50)

def touch (tile : ι → UnitSquare) (d : TransportDirection) (p : Point) (x : ℝ) (i : ι) :=
  ∃ y, |y - p.2| ≤ 1 / 100 ∧ d.physical (x, y) ∈ (tile i).openTile

structure NormalLine (tile : ι → UnitSquare) (d : TransportDirection) (p : Point)
    (ρ η x : ℝ) : Prop where
  pos : 0 < η
  small : η ≤ 1 / 100
  trim : 8 * η ≤ ρ
  tilt : ∀ i, touch tile d p x i → (tile i).inclination ≤ η / 64
  core : ∀ i, touch tile d p x i → |x - transverse tile d 1 i| ≤ 1 / 2 - ρ
  dis : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile

theorem extent {h : ℝ} (tilt : (tile i).inclination ≤ h)
    (mem : d.physical (x, y) ∈ (tile i).openTile) :
    |x - transverse tile d 1 i| ≤ 1 / 2 + h ∧ |y - level tile d i| ≤ 1 / 2 + h := by
  have u := tile_extent tilt ((tile i).openTile_subset_closedTile mem)
  rw [transverse, one_mul]
  cases d
  · exact u
  · exact u.symm

namespace NormalLine

variable (N : NormalLine tile d p ρ η x)
include N

theorem reach (hi : touch tile d p x i) : |level tile d i - p.2| ≤ 51 / 100 + η / 64 := by
  obtain ⟨y,hy,m⟩ := hi
  have u := (extent (N.tilt i ⟨y,hy,m⟩) m).2
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp hy,abs_le.mp u])

theorem separate (hi : touch tile d p x i) (hj : touch tile d p x j) (ne : i ≠ j) :
    1 - η / 32 ≤ |level tile d j - level tile d i| := by
  have sep : 1 - 2 * (η / 64) ≤ |transverse tile d 1 j - transverse tile d 1 i| ∨
      1 - 2 * (η / 64) ≤ |level tile d j - level tile d i| := by
    have u := tile_separation (N.tilt _ hi) (N.tilt _ hj) (N.dis ne)
    simp only [transverse,one_mul]
    cases d
    · exact u
    · exact u.symm
  rcases sep with a | b
  · rw [le_abs] at a
    rcases a with a | a <;> linarith [abs_le.mp (N.core i hi),abs_le.mp (N.core j hj),N.trim,N.pos]
  linarith

theorem ordered (hi : touch tile d p x i) (hj : touch tile d p x j)
    (lt : level tile d i < level tile d j) :
    1 - η / 32 ≤ level tile d j - level tile d i ∧
    |p.2 - level tile d i - 1 / 2| ≤ 3 / 200 ∧
    ∀ k, touch tile d p x k → k = i ∨ k = j := by
  have u := N.separate hi hj (by rintro rfl; exact lt.ne rfl)
  rw [abs_of_pos (sub_pos.mpr lt)] at u
  have a := abs_le.mp (N.reach hi)
  have b := abs_le.mp (N.reach hj)
  refine ⟨u,abs_le.mpr (by constructor <;> linarith [N.small]),?_⟩
  intro k hk
  by_contra! e
  have c := abs_le.mp (N.reach hk)
  rcases le_abs.mp (N.separate hk hi e.1) with l | l <;>
    rcases le_abs.mp (N.separate hk hj e.2) with r | r <;> linarith [N.small]

theorem dichotomy :
    (∀ i, touch tile d p x i → ∀ j, touch tile d p x j → i = j) ∨
    ∃ i j, touch tile d p x i ∧ touch tile d p x j ∧ level tile d i < level tile d j := by
  by_cases h : ∀ i, touch tile d p x i → ∀ j, touch tile d p x j → i = j
  · exact Or.inl h
  push Not at h
  obtain ⟨i,hi,j,hj,ne⟩ := h
  rcases le_abs.mp (N.separate hi hj ne) with l | l
  · exact Or.inr ⟨i,j,hi,hj,by linarith [N.small]⟩
  exact Or.inr ⟨j,i,hj,hi,by linarith [N.small]⟩

end NormalLine

end SquarePacking.WastedSpace.SharpWaste.Charging
