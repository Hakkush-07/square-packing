module

public import SquarePacking.WastedSpace.SharpWaste.BoxWaste
public import SquarePacking.Transport.PhaseTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Chords and the lateral edges of a tile

Work in section coordinates with the second variable running along the
line. The tile angle here is relative to the section frame and need not
be in the principal interval.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

/-- The open chord at transverse position `x`. A side lying on the line
has empty open chord. -/
def chord (q : UnitSquare) (x : ℝ) : Set ℝ := Prod.mk x ⁻¹' q.openTile

theorem isOpen_chord (q : UnitSquare) (x : ℝ) : IsOpen (chord q x) :=
  q.isOpen_openTile.preimage (continuous_const.prodMk continuous_id')

theorem chord_subset (q : UnitSquare) (x : ℝ) :
    chord q x ⊆ Icc (q.center.2 - 1) (q.center.2 + 1) := by
  intro t ht
  exact (disk_subset_box _ _ (q.closedTile_subset_disk (q.openTile_subset_closedTile ht))).2

/-- Both ends of a nonempty open chord are on the boundary, even at a vertex. -/
theorem chord_endpoints {q : UnitSquare} {x : ℝ} (h : (chord q x).Nonempty) :
    ∃ a b : ℝ, a < b ∧ chord q x = Ioo a b ∧
      (x, a) ∈ q.closedTile ∧ (x, b) ∈ q.closedTile := by
  let line := (AffineMap.const ℝ ℝ x).prod (AffineMap.id ℝ ℝ)
  have cv : Convex ℝ (chord q x) := by
    have ho : Convex ℝ q.openTile := q.interior_closedTile ▸ q.convex_closedTile.interior
    exact ho.affine_preimage line
  have hb := bddBelow_Icc.mono (chord_subset q x)
  have ha := bddAbove_Icc.mono (chord_subset q x)
  have hsub : chord q x ⊆ Ioo (sInf (chord q x)) (sSup (chord q x)) := by
    have e := interior_mono (show chord q x ⊆ Icc (sInf (chord q x)) (sSup (chord q x))
      from fun _ ht => ⟨csInf_le hb ht, le_csSup ha ht⟩)
    rwa [(isOpen_chord q x).interior_eq, interior_Icc] at e
  have hab := nonempty_Ioo.mp (h.mono hsub)
  have eq := Subset.antisymm hsub ((cv.isConnected h).Ioo_csInf_csSup_subset hb ha)
  have cl : closure (chord q x) ⊆ Prod.mk x ⁻¹' q.closedTile :=
    closure_minimal (fun _ ht => q.openTile_subset_closedTile ht)
      (q.isClosed_closedTile.preimage (continuous_const.prodMk continuous_id'))
  rw [eq, closure_Ioo hab.ne] at cl
  exact ⟨_, _, hab, eq, cl (left_mem_Icc.mpr hab.le), cl (right_mem_Icc.mpr hab.le)⟩

/-- Projection onto the transverse axis of the lateral edge with first coordinate `u`. -/
def sideProjection (q : UnitSquare) (u : ℝ) : Set ℝ :=
  let c := q.center.1 + u * Real.cos q.angle
  Icc (c - |Real.sin q.angle| / 2) (c + |Real.sin q.angle| / 2)

def sideShadow (q : UnitSquare) : Set ℝ :=
  sideProjection q (-(1 / 2)) ∪ sideProjection q (1 / 2)

theorem measurable_sideShadow (q : UnitSquare) : MeasurableSet (sideShadow q) :=
  measurableSet_Icc.union measurableSet_Icc

theorem volume_sideShadow (q : UnitSquare) :
    volume (sideShadow q) ≤ ENNReal.ofReal (2 * |q.angle|) := by
  have side (u) : volume (sideProjection q u) ≤ ENNReal.ofReal |q.angle| := by
    simp only [sideProjection, Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.abs_sin_le_abs (x := q.angle)])
  apply (measure_union_le _ _).trans
  rw [two_mul, ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact add_le_add (side _) (side _)

theorem mem_sideShadow {q : UnitSquare} {p : Point} (h : p ∈ q.lateralEdges) :
    p.1 ∈ sideShadow q := by
  have aux (u t : ℝ) (ht : t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
      (q.verticalLine u t).1 ∈ sideProjection q u := by
    have e := mul_le_mul_of_nonneg_right (abs_le.mpr ht) (abs_nonneg (Real.sin q.angle))
    rw [← abs_mul, abs_le] at e
    simp only [UnitSquare.verticalLine, sideProjection, mem_Icc]
    constructor <;> linarith
  rcases h with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
  · exact Or.inl (aux _ t ht)
  · exact Or.inr (aux _ t ht)

/-- Along a line missing the lateral edges the intrinsic coordinate at
each boundary point is an integer after shifting it by one half. -/
theorem chord_end_coord {q : UnitSquare} {x y : ℝ} (hx : x ∉ sideShadow q)
    (hc : (x, y) ∈ q.closedTile) (ho : y ∉ chord q x) :
    (q.coord (x, y)).2 + 1 / 2 = 0 ∨ (q.coord (x, y)).2 + 1 / 2 = 1 := by
  change (q.coord (x, y)).1 ∈ Icc _ _ ∧ (q.coord (x, y)).2 ∈ Icc _ _ at hc
  have hu : |(q.coord (x, y)).1| < 1 / 2 :=
    lt_of_le_of_ne (abs_le.mpr hc.1) fun e =>
      hx (mem_sideShadow ((q.mem_lateralEdges_iff _).mpr ⟨e, abs_le.mpr hc.2⟩))
  have hv : (q.coord (x, y)).2 ∉ Ioo (-(1 / 2)) (1 / 2) :=
    fun h => ho ⟨abs_lt.mp hu, h⟩
  simp only [mem_Ioo, not_and_or, not_lt] at hv
  rcases hv with h | h
  · left; linarith [hc.2.1]
  · right; linarith [hc.2.2]

end SquarePacking.WastedSpace.SharpWaste
