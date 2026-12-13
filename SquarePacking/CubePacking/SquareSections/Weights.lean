module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

/-! # The reflected height and weight table for a slab of height five -/

@[expose] public section

namespace SquarePacking.CubePacking.SquareSections

structure Row where
  hundredths : ℕ
  area : ℕ
  bonus : ℕ
  deriving DecidableEq, Repr

/-- One row for each height in the lower half, including the midpoint. -/
def rows : List Row :=
  [⟨79, 9860, 0⟩, ⟨85, 0, 26644⟩, ⟨86, 1342, 0⟩, ⟨87, 1065, 0⟩, ⟨88, 774, 0⟩,
   ⟨89, 620, 0⟩, ⟨90, 3520, 0⟩, ⟨91, 899, 0⟩, ⟨92, 1536, 0⟩, ⟨93, 1271, 0⟩,
   ⟨94, 1064, 0⟩, ⟨95, 5967, 0⟩, ⟨96, 2584, 0⟩, ⟨97, 2126, 0⟩, ⟨98, 4105, 0⟩,
   ⟨99, 3618, 0⟩, ⟨100, 33498, 0⟩, ⟨103, 737, 0⟩, ⟨105, 518, 0⟩, ⟨107, 446, 0⟩,
   ⟨109, 363, 0⟩, ⟨111, 267, 0⟩, ⟨113, 777, 0⟩, ⟨115, 180, 0⟩, ⟨117, 613, 0⟩,
   ⟨119, 443, 0⟩, ⟨121, 430, 0⟩, ⟨123, 341, 0⟩, ⟨125, 1209, 0⟩, ⟨127, 1618, 0⟩,
   ⟨129, 187, 0⟩, ⟨131, 457, 0⟩, ⟨133, 1614, 0⟩, ⟨135, 577, 0⟩, ⟨137, 1014, 0⟩,
   ⟨139, 1417, 0⟩, ⟨150, 20856, 0⟩, ⟨155, 0, 592⟩, ⟨161, 0, 1037⟩, ⟨162, 0, 233⟩,
   ⟨167, 18299, 0⟩, ⟨169, 1008, 0⟩, ⟨190, 1556, 0⟩, ⟨191, 898, 0⟩, ⟨192, 1069, 0⟩,
   ⟨193, 3054, 0⟩, ⟨194, 354, 0⟩, ⟨195, 421, 0⟩, ⟨196, 2134, 0⟩, ⟨197, 382, 0⟩,
   ⟨198, 3122, 0⟩, ⟨199, 123, 0⟩, ⟨200, 31824, 0⟩, ⟨201, 296, 0⟩, ⟨202, 308, 0⟩,
   ⟨203, 981, 0⟩, ⟨204, 303, 0⟩, ⟨205, 689, 0⟩, ⟨206, 378, 0⟩, ⟨207, 741, 0⟩,
   ⟨209, 539, 0⟩, ⟨211, 1233, 0⟩, ⟨213, 511, 0⟩, ⟨215, 712, 0⟩, ⟨217, 135, 0⟩,
   ⟨219, 483, 0⟩, ⟨221, 964, 0⟩, ⟨223, 1092, 0⟩, ⟨231, 5461, 0⟩, ⟨233, 173, 0⟩,
   ⟨235, 0, 247⟩, ⟨240, 0, 379⟩, ⟨245, 0, 668⟩, ⟨250, 18156, 0⟩]

theorem row_count : rows.length = 74 := rfl

abbrev Plane := Fin 74 × Bool

/-- Reflection counts the midpoint twice, just as in both external verifiers. -/
def hundredths (j : Plane) : ℕ :=
  let i := (rows.get j.1).hundredths
  if j.2 then 500 - i else i

noncomputable def height (j : Plane) : ℝ := (hundredths j : ℝ) / 100

def area (j : Plane) : ℕ := (rows.get j.1).area

def bonus (j : Plane) : ℕ := (rows.get j.1).bonus

set_option maxRecDepth 8000 in
theorem area_total : ∑ j, area j = 410624 := by decide +kernel

set_option maxRecDepth 8000 in
theorem bonus_total : ∑ j, bonus j = 59600 := by decide +kernel

def bonusPlanes : Finset Plane := Finset.univ.filter fun j => 0 < bonus j

theorem mem_bonusPlanes (j : Plane) : j ∈ bonusPlanes ↔ 0 < bonus j := by simp [bonusPlanes]

set_option maxRecDepth 8000 in
/-- Fourteen distinct heights carry a positive square weight. -/
theorem bonus_heights : bonusPlanes.image hundredths =
    {85, 155, 161, 162, 235, 240, 245, 255, 260, 265, 338, 339, 345, 415} := by
  decide +kernel

set_option maxRecDepth 8000 in
theorem bonusPlanes_nonempty : bonusPlanes.Nonempty :=
  ⟨(1, false), (mem_bonusPlanes _).mpr (by decide +kernel)⟩

end SquarePacking.CubePacking.SquareSections
