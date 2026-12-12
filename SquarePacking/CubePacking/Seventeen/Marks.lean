module

public import SquarePacking.CubePacking.Seventeen.Views
public import SquarePacking.CubePacking.Seventeen.Incidence
public import SquarePacking.CubePacking.NineteenMarks
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-! # Forty-two marks, counted in disjoint closed tiles

The six face centres and twenty-four shifted vertices are the light marks.
The twelve edge midpoints have weight two. The container centre is used only
to distinguish central tiles, never in the weight count. -/

@[expose] public section
noncomputable section

namespace SquarePacking.CubePacking.Seventeen

open Finset

abbrev Tile := Fin 17
abbrev Flag := Vertex × Direction
abbrev Light := Face ⊕ Flag

def origin : Point3 := fun _ => 3 / 2

def sign (v : Vertex) (i : Direction) : ℝ := if v.val.testBit i.val then 1 else -1

def facePoint (f : Face) : Point3 := fun j =>
  3 / 2 + if j.val = f.val / 2 then (if f.val % 2 = 1 then 1 / 2 else -(1 / 2)) else 0

def edgePoint (e : Edge) : Point3 := fun j =>
  3 / 2 + if j = along e then 0 else sign (base e) j / 2

/-- Coordinate i stays at distance 1/2, the other two move out to 3/5. -/
def shifted (v : Vertex) (i : Direction) : Point3 := fun j =>
  3 / 2 + sign v j * (if j = i then 1 / 2 else 3 / 5)

def lightPoint : Light → Point3
  | .inl f => facePoint f
  | .inr (v, i) => shifted v i

open Classical in
def light (q : UnitCube) : Finset Light := univ.filter (fun p => lightPoint p ∈ q.closedTile)
open Classical in
def mids (q : UnitCube) : Finset Edge := univ.filter (fun e => edgePoint e ∈ q.closedTile)
def onFace (q : UnitCube) (f : Face) := facePoint f ∈ q.closedTile
def tripleAt (q : UnitCube) (v : Vertex) := ∀ i, shifted v i ∈ q.closedTile

theorem light_count : Fintype.card Light = 30 := by simp [Light, Face, Flag, Vertex, Direction]
theorem mark_count : Fintype.card (Light ⊕ Edge) = 42 := by
  rw [Fintype.card_sum, light_count]; rfl
theorem total_weight : Fintype.card Light + 2 * Fintype.card Edge = 54 := by
  rw [light_count]; rfl

@[simp] theorem mem_light {q : UnitCube} {p : Light} :
    p ∈ light q ↔ lightPoint p ∈ q.closedTile := by simp [light]
@[simp] theorem mem_mids {q : UnitCube} {e : Edge} :
    e ∈ mids q ↔ edgePoint e ∈ q.closedTile := by simp [mids]

def Central (q : UnitCube) : Prop :=
  origin ∈ q.closedTile ∧ ∀ i : Direction, onFace q (side 0 i) ∨ onFace q (side 7 i)

/-- The three square patches at a corner, with radial coordinates in [0.5, 0.775]. -/
def patch (v : Vertex) : Set Point3 :=
  {p | (∀ j, sign v j * (p j - 3 / 2) ∈ Set.Icc (1 / 2 : ℝ) (31 / 40)) ∧
       ∃ i, sign v i * (p i - 3 / 2) = 1 / 2}

/-- The signs and large coordinate from the corner classification. -/
def cornerRegion (q : UnitCube) (v : Vertex) : Prop :=
  (∀ i, 0 ≤ sign v i * (q.center i - 3 / 2)) ∧
  ∃ i, 1 / 2 ≤ sign v i * (q.center i - 3 / 2)

/-- Index the no-edge tiles by a central slot or one of the eight corners. -/
def AtSlot (q : UnitCube) : Option Vertex → Prop
  | none => Central q
  | some v => tripleAt q v ∧ cornerRegion q v

/-- The patch assertion for an outer tile with no edge midpoint. -/
def CornerPatch : Prop :=
  ∀ (q : UnitCube) (v : Vertex), q.closedTile ⊆ container 3 → mids q = ∅ →
    cornerRegion q v → tripleAt q v → patch v ⊆ q.closedTile

/-- The three compulsory light marks of a slot. Any shifted mark among
them identifies the slot uniquely. -/
theorem AtSlot.support {q : UnitCube} {s : Option Vertex} (h : AtSlot q s) :
    ∃ A : Finset Light, A ⊆ light q ∧ A.card = 3 ∧
      ∀ v i, Sum.inr (v, i) ∈ A → s = some v := by
  have enough (f : Direction → Light) (hf : Function.Injective f)
      (hm : ∀ i, f i ∈ light q) : univ.image f ⊆ light q ∧ (univ.image f).card = 3 := by
    refine ⟨image_subset_iff.mpr fun i _ => hm i, ?_⟩
    rw [card_image_of_injective _ hf]
    rfl
  cases s with
  | some v =>
    obtain ⟨hs, hc⟩ := enough (fun i => .inr (v, i)) (by intro i j; simp)
      (fun i => mem_light.mpr (h.1 i))
    exact ⟨_, hs, hc, by simp⟩
  | none =>
    change Central q at h
    have chooseSide (i : Direction) :
        ∃ f : Face, f.val / 2 = i.val ∧ onFace q f := by
      rcases h.2 i with hi | hi
      · exact ⟨side 0 i, by fin_cases i <;> decide, hi⟩
      · exact ⟨side 7 i, by fin_cases i <;> decide, hi⟩
    choose f hf hm using chooseSide
    have hi : Function.Injective (fun i => (Sum.inl (f i) : Light)) := by
      intro i j he
      have e : f i = f j := Sum.inl.inj he
      exact Fin.ext (by rw [← hf, e, hf])
    obtain ⟨hs, hc⟩ := enough _ hi (fun i => mem_light.mpr (hm i))
    exact ⟨_, hs, hc, by simp⟩

theorem AtSlot.three {q : UnitCube} {s : Option Vertex} (h : AtSlot q s) :
    3 ≤ (light q).card := by
  obtain ⟨_, hs, hc, _⟩ := h.support
  exact hc.symm.trans_le (card_le_card hs)

end SquarePacking.CubePacking.Seventeen
