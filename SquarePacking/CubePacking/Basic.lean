module

public import SquarePacking.HypercubePacking.Basic

/-! # Unit cubes and finite packings in three dimensions

Physical coordinates use the product Lebesgue measure. An orientation acts on the same
coordinates with their Euclidean inner product, so tiles may be rotated independently.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.CubePacking

abbrev Point3 := HypercubePacking.Point 3
abbrev Euclidean3 := HypercubePacking.Euclidean 3

/-- The container with opposite vertices at the origin and `(x, x, x)`. -/
def container (x : ℝ) : Set Point3 := Icc 0 (fun _ => x)

theorem volume_container (x : ℝ) : volume (container x) = ENNReal.ofReal x ^ 3 := by
  simp [container, Real.volume_Icc_pi]

abbrev UnitCube := HypercubePacking.UnitCube 3

namespace UnitCube

/-- The linear map taking physical displacement to displacement in the frame of the cube. -/
def frame (q : UnitCube) : Point3 ≃L[ℝ] Point3 :=
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  (e.symm.trans q.orientation.symm.toContinuousLinearEquiv).trans e

def coord (q : UnitCube) (p : Point3) : Point3 := q.frame (p - q.center)

def closedTile (q : UnitCube) : Set Point3 :=
  q.coord ⁻¹' Icc (fun _ => -(1 / 2 : ℝ)) (fun _ => 1 / 2)

def openTile (q : UnitCube) : Set Point3 :=
  q.coord ⁻¹' univ.pi (fun _ => Ioo (-(1 / 2 : ℝ)) (1 / 2))

theorem mem_closedTile {q : UnitCube} {p : Point3} :
    p ∈ q.closedTile ↔ ∀ j, |q.coord p j| ≤ 1 / 2 :=
  HypercubePacking.UnitCube.mem_closedTile (q := q) (p := p)

theorem mem_openTile {q : UnitCube} {p : Point3} :
    p ∈ q.openTile ↔ ∀ j, |q.coord p j| < 1 / 2 :=
  HypercubePacking.UnitCube.mem_openTile (q := q) (p := p)

theorem openTile_subset_closedTile (q : UnitCube) : q.openTile ⊆ q.closedTile :=
  HypercubePacking.UnitCube.openTile_subset_closedTile q

theorem continuous_coord (q : UnitCube) : Continuous q.coord :=
  HypercubePacking.UnitCube.continuous_coord q

theorem isClosed_closedTile (q : UnitCube) : IsClosed q.closedTile :=
  HypercubePacking.UnitCube.isClosed_closedTile q

theorem isOpen_openTile (q : UnitCube) : IsOpen q.openTile :=
  HypercubePacking.UnitCube.isOpen_openTile q

@[simp] theorem interior_closedTile (q : UnitCube) : interior q.closedTile = q.openTile :=
  HypercubePacking.UnitCube.interior_closedTile q

theorem measurePreserving_coord (q : UnitCube) : MeasurePreserving q.coord volume volume :=
  HypercubePacking.UnitCube.measurePreserving_coord q

@[simp] theorem volume_openTile (q : UnitCube) : volume q.openTile = 1 :=
  HypercubePacking.UnitCube.volume_openTile q

@[simp] theorem volume_closedTile (q : UnitCube) : volume q.closedTile = 1 :=
  HypercubePacking.UnitCube.volume_closedTile q

end UnitCube

/-- Shared faces are allowed. Each unit cube has its own orthogonal frame. -/
abbrev Packing (ι : Type*) (x : ℝ) := HypercubePacking.Packing 3 ι x

namespace Packing

variable {ι : Type*} {x : ℝ}

abbrev tile (P : Packing ι x) (i : ι) : UnitCube := HypercubePacking.Packing.tile P i

def ofEmbedding {κ : Type*} (P : Packing ι x) (e : κ ↪ ι) : Packing κ x :=
  HypercubePacking.Packing.ofEmbedding P e

theorem card_le_volume [Fintype ι] (P : Packing ι x) (hx : 0 ≤ x) :
    (Fintype.card ι : ℝ) ≤ x ^ 3 :=
  HypercubePacking.Packing.card_le_volume P hx

end Packing

/-- The integer grid, with all cubes in the identity orientation. -/
abbrev integerGrid (k : ℕ) : Packing (Fin 3 → Fin k) k := HypercubePacking.integerGrid 3 k

end SquarePacking.CubePacking
