module

public import SquarePacking.SquareCovering.Lower.Density
public import SquarePacking.SquareCovering.Lower.Stability
public import SquarePacking.Geometry.RealExteriorGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Completing a finite cover outside the four walls -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace SquarePacking.SquareCovering

variable {n : ℕ} {t : Fin n → UnitSquare} {L : ℝ}

/-- Use the four exterior grids also used for packing real rectangles. -/
def complete (t : Fin n → UnitSquare) (L : ℝ) :
    Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ)) → UnitSquare :=
  Sum.elim t fun z => z.1.cell L L z.2

/-- Every overlap of the completed plane cover is already charged to a
remainder of the original cover. Exterior cells have disjoint interiors. -/
theorem complete_overlaps (t : Fin n → UnitSquare) (hL : 0 ≤ L) :
    OverlapsIn (complete t L) (exceptional t L) := by
  have out (i : Fin n) (z : ExteriorQuadrant × (ℕ × ℕ)) {p : Point}
      (hi : p ∈ (t i).openTile) (hz : p ∈ (z.1.cell L L z.2).openTile) :
      p ∈ exceptional t L := by
    refine mem_iUnion.mpr ⟨i, (t i).openTile_subset_closedTile hi, fun h => ?_⟩
    exact disjoint_left.mp (z.1.openTile_disjoint_rect L L z.2) hz (owned_subset t L i h).1
  rintro (i | z) (j | w) ne p ⟨hi, hj⟩
  · by_cases h : p ∈ owned t L i
    · have hj' : p ∉ owned t L j :=
        disjoint_left.mp (owned_disjoint t L (fun e => ne (congrArg Sum.inl e))) h
      exact mem_iUnion.mpr ⟨j, (t j).openTile_subset_closedTile hj, hj'⟩
    · exact mem_iUnion.mpr ⟨i, (t i).openTile_subset_closedTile hi, h⟩
  · exact out i w hi hj
  · exact out j z hj hi
  · exact (disjoint_left.mp (ExteriorQuadrant.disjoint_cells hL hL
      (fun e => ne (congrArg Sum.inr e))) hi hj).elim

/-- An actual orientation available at a point of the completed cover. -/
def Label (t : Fin n → UnitSquare) (L : ℝ) (p : Point) (a : ℝ) : Prop :=
  ∃ i, p ∈ (complete t L i).closedTile ∧ (complete t L i).angle = a

theorem label_tile (L : ℝ) {i : Fin n} {p : Point} (hp : p ∈ (t i).closedTile) :
    Label t L p (t i).angle := ⟨.inl i, hp, rfl⟩

theorem label_outside (t : Fin n → UnitSquare) (hL : 0 ≤ L) {p : Point}
    (hp : p ∉ rect L L) : Label t L p 0 := by
  obtain ⟨z, hz⟩ := ExteriorQuadrant.exists_cell_outside hL hp
  exact ⟨.inr z, hz, rfl⟩

def ownerAngle (t : Fin n → UnitSquare) (L : ℝ) (p : Point) : ℝ :=
  ∑ i, (owned t L i).indicator (fun _ => (t i).angle) p

theorem ownerAngle_eq {p : Point} {i : Fin n} (hp : p ∈ owned t L i) :
    ownerAngle t L p = (t i).angle := by
  rw [ownerAngle, Finset.sum_eq_single i, indicator_of_mem hp]
  · exact fun j _ h => indicator_of_notMem
      (fun hj => disjoint_left.mp (owned_disjoint t L h) hj hp) _
  · simp

theorem ownerAngle_off {p : Point} (hp : p ∉ rect L L) : ownerAngle t L p = 0 :=
  Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun h => hp (owned_subset t L i h).1) _

theorem Covers.label (c : Covers t (rect L L)) (hL : 0 ≤ L) (p : Point) :
    Label t L p (ownerAngle t L p) := by
  by_cases hp : p ∈ rect L L
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (c.union_owned.symm ▸ hp : p ∈ ⋃ i, owned t L i)
    rw [ownerAngle_eq hi]
    exact label_tile _ (owned_subset t L i hi).2
  · rw [ownerAngle_off hp]
    exact label_outside t hL hp

/-- A single integrable local bound controls every choice of labels
within a radius-four disk, including comparisons across a wall. -/
structure Control (t : Fin n → UnitSquare) (L : ℝ) (f : Point → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ f p
  integrable : Integrable f
  compare : ∀ ⦃p x y : Point⦄ ⦃a b : ℝ⦄, x ∈ disk p 4 → y ∈ disk p 4 →
    Label t L x a → Label t L y b → orientationDist a b ≤ f p

theorem exists_control :
    ∃ K > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L : ℝ}, 0 ≤ L →
      Covers t (rect L L) → ∃ f, Control t L f ∧ (∫ p, f p) ≤ K * (n - L ^ 2) := by
  obtain ⟨C, hc, localBound⟩ := exists_angle_control.{0}
  refine ⟨C * (diskArea 12).toReal + 1, by positivity, fun {n t L} hL c => ?_⟩
  let B := exceptional t L
  have plane (p : Point) : ∃ i, p ∈ (complete t L i).closedTile := by
    obtain ⟨i, hi, _⟩ := c.label hL p
    exact ⟨i, hi⟩
  have fin : volume B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (c.exceptional_le hL)
  have m := (measurable_localWaste B 12).aemeasurable (μ := volume)
  have hf := integrable_toReal_of_lintegral_ne_top m
    (by rw [lintegral_localWaste]; exact ENNReal.mul_ne_top (diskArea_ne_top _) fin)
  refine ⟨fun p => C * (localWaste B 12 p).toReal,
    ⟨fun _ => by positivity, hf.const_mul C, ?_⟩, ?_⟩
  · rintro p x y a b hx hy ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
    exact localBound _ _ B (measurable_exceptional t L) (complete_overlaps t hL)
      plane p i j ⟨x, hx, hi⟩ ⟨y, hy, hj⟩
  · have he : 0 ≤ (n : ℝ) - L ^ 2 := by
      simpa only [sq, Fintype.card_fin, sub_nonneg] using c.area_le_card hL hL
    rw [integral_const_mul, integral_toReal m
      (ae_of_all _ fun p => (localWaste_ne_top B 12 p).lt_top),
      lintegral_localWaste, ENNReal.toReal_mul, ← mul_assoc]
    have h : (volume B).toReal ≤ (n : ℝ) - L ^ 2 :=
      (ENNReal.le_ofReal_iff_toReal_le fin he).mp (c.exceptional_le hL)
    exact mul_le_mul (by linarith) h ENNReal.toReal_nonneg (by positivity)

end SquarePacking.SquareCovering
