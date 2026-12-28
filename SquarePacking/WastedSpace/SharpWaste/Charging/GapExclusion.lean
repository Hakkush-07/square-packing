module

public import SquarePacking.WastedSpace.SharpWaste.Charging.SmoothSite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Excluding the same ordered pair from the smooth charge

Parallel windows have disjoint working interiors. An interior
slab contact forces every nearby sample into its own window
and strictly inside the omitted part of that window.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

open scoped NNReal

variable {ι : Type*} {tile : ι → UnitSquare} {K L : Contact ι}

/-- The windows use section coordinates. For a fixed normal,
overlap at a working point identifies the window. -/
structure Windows (α : Type*) where
  region : TransportDirection → α → Set Point
  centers : TransportDirection → α → Finset ℝ
  unique : ∀ d i j p, p ∈ region d i → p ∈ region d j → i = j

def workingRegion {v : Point → ℝ} {t₀ : ℝ} (F : TransverseFlow v t₀) (a b l r : ℝ) :=
  {p : Point | l < p.2 ∧ p.2 < r ∧ F.position p.2 a < p.1 ∧ p.1 < F.position p.2 b}

variable {α : Type*} {W : Windows α} {i j : α} {t : ℝ}

/-- A slab owns the contact when the lower row is close to its
predicted level and the contact has enough room at the edges. -/
structure SlabUse (W : Windows α) (tile : ι → UnitSquare) (K : Contact ι) (i : α) (t : ℝ) :
    Prop where
  chosen : t ∈ W.centers K.normal i
  row : |(K.low tile).center.2 - (t - 1 / 2)| ≤ 1 / 20
  inside : ∀ p, K.nearFace tile p → K.normal.physical.symm p ∈ W.region K.normal i

def SmoothUse (W : Windows α) (tile : ι → UnitSquare) (K : Contact ι) :=
  ∃ j p, K.nearFace tile p ∧ K.normal.physical.symm p ∈ W.region K.normal j ∧
    outside (W.centers K.normal j) (K.normal.physical.symm p).2

theorem slab_use {v : Point → ℝ} {t₀ a b l r : ℝ} (F : TransverseFlow v t₀)
    (speed : ∀ q, ‖v q‖ ≤ 1) (region : W.region K.normal i = workingRegion F a b l r)
    (chosen : t ∈ W.centers K.normal i) (time : t ∈ Icc (l + 1) (r - 1))
    (row : |(K.low tile).center.2 - (t - 1 / 2)| ≤ 1 / 20)
    (room : (K.low tile).center.1 ∈ Icc (F.position t a + 2) (F.position t b - 2)) :
    SlabUse W tile K i t := by
  refine ⟨chosen, row, ?_⟩
  intro p near
  let q := K.normal.physical.symm p
  have y : |q.2 - t| < 1 / 8 := abs_lt.mpr (by
    constructor <;> linarith [abs_le.mp near.2, abs_le.mp row])
  have shift (c) : |F.position q.2 c - F.position t c| < 1 / 8 := by
    have h := (F.lipschitz_trajectory (L := 1) (by simpa using speed) c).dist_le_mul q.2 t
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h
    exact h.trans_lt y
  rw [region]
  change l < q.2 ∧ q.2 < r ∧ F.position q.2 a < q.1 ∧ q.1 < F.position q.2 b
  exact ⟨by linarith [time.1, abs_lt.mp y], by linarith [time.2, abs_lt.mp y],
    by linarith [room.1, abs_lt.mp (shift a), abs_le.mp near.1],
    by linarith [room.2, abs_lt.mp (shift b), abs_le.mp near.1]⟩

theorem SlabUse.excludes (D : SlabUse W tile K i t) : ¬SmoothUse W tile K := by
  rintro ⟨j, p, near, inside, live⟩
  obtain rfl := W.unique _ _ _ _ (D.inside _ near) inside
  exact (live t D.chosen).not_gt (abs_lt.mpr (by
    constructor <;> linarith [abs_le.mp D.row, abs_le.mp near.2]))

theorem disjoint_charges {η c w c' w' : ℝ}
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (D : K.Valid tile η c w) (E : L.Valid tile η c' w')
    (used : SlabUse W tile K i t) (smooth : SmoothUse W tile L) :
    Disjoint (K.gap tile c w) (L.gap tile c' w') := by
  rw [disjoint_left]
  intro p hp hq
  obtain rfl := Contact.unique hd (D.hole hd hp).1 (E.hole hd hq).1
  exact used.excludes smooth

end SquarePacking.WastedSpace.SharpWaste.Charging
