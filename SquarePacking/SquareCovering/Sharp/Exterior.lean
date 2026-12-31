module

public import SquarePacking.SquareCovering.Sharp.Regularity
public import SquarePacking.Transport.RealIncomingPhase
public import SquarePacking.SquareCovering.Rigidity.Current.Smoothing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import all SquarePacking.Geometry.RealExteriorGrid

/-! # The incoming and outgoing step functions on exterior sections -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open Rigidity.Current

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s l r : ℝ}
  {d : TransportDirection} {H : ℝ} {p : Point} {i : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))}

theorem entry_zero (t : Fin n → UnitSquare) (L : ℝ) (hp : 0 < δ)
    (hs : δ ≤ Real.pi / 8) (d : TransportDirection) (start : s ≤ -1) (y : ℝ) :
    vector t L δ (d.physical (y, s)) = 0 ∧ speed t L δ (d.physical (y, s)) = 0 := by
  apply fields_zero t hp hs
  intro x hx h
  have a := abs_lt.mp (disk_coord hx).1
  have b := abs_lt.mp (disk_coord hx).2
  cases d with
  | vertical => change _ ∧ x.2 - s < _ at b; linarith [h.2.1]
  | horizontal => change _ ∧ x.1 - s < _ at a; linarith [h.1.1]

theorem far_original (c : Covers t (rect L L)) (opt : n = number ⊤ L)
    (d : TransportDirection) {p : Point} (far : p.2 ≤ -2 ∨ L + 2 ≤ p.2) (i : Fin n) :
    d.physical p ∉ (t i).closedTile := by
  intro hit
  obtain ⟨x, hx, h, _⟩ := essential c opt i
  have a := disk_coord ((t i).closedTile_subset_disk h)
  have b := disk_coord ((t i).closedTile_subset_disk hit)
  cases d with
  | vertical =>
    change |p.1 - _| < _ ∧ |p.2 - _| < _ at b
    rcases far with f | f <;> linarith only [abs_lt.mp a.2, abs_lt.mp b.2, hx.2.1, hx.2.2, f]
  | horizontal =>
    change |p.2 - _| < _ ∧ |p.1 - _| < _ at b
    rcases far with f | f <;> linarith only [abs_lt.mp a.1, abs_lt.mp b.1, hx.1.1, hx.1.2, f]

def entering (L : ℝ) (d : TransportDirection) (x : ℝ) : ℂ :=
  match d with
  | .vertical => if L < x then gridPhase L else 1
  | .horizontal => if x < 0 then gridPhase L else 1

def leaving (L : ℝ) (d : TransportDirection) (x : ℝ) : ℂ :=
  match d with
  | .vertical => if 0 < x then gridPhase L else 1
  | .horizontal => if x < L then gridPhase L else 1

private theorem grid_step (hl : 0 ≤ L) (d : TransportDirection) (q : ExteriorQuadrant)
    (j : ℕ × ℕ) {p : Point} (hit : d.physical p ∈ (q.cell L L j).closedTile)
    (x0 : p.1 ≠ 0) (xl : p.1 ≠ L) :
    let v := (d.sectionTile (q.cell L L j)).verticalPhase p
    (p.2 ≤ -2 → v = entering L d p.1) ∧ (L + 2 ≤ p.2 → v = leaving L d p.1) := by
  have a := q.closedTile_subset_region L L j hit
  dsimp only [ExteriorQuadrant.cell]
  rw [d.verticalPhase_translated_gridSquare]
  have idp (x : Point) : (LinearIsometryEquiv.refl ℝ Point).symm x = x := rfl
  cases d <;> cases q <;>
    simp [ExteriorQuadrant.region, ExteriorQuadrant.anchor, ExteriorQuadrant.ray,
      ExteriorQuadrant.positiveAxes, TransportDirection.physical, entering, leaving, idp] at a ⊢ <;>
    grind

/-- One full-measure set of heights, then almost every transverse point.
This permits a common choice before any flow labels are selected. -/
theorem exterior_phases (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (d : TransportDirection) :
    ∀ᵐ u : ℝ, ∀ᵐ x : ℝ,
      (u ≤ -2 → fullPhase d (complete t L) (x, u) = entering L d x) ∧
      (L + 2 ≤ u → fullPhase d (complete t L) (x, u) = leaving L d x) := by
  have e := (physical_preserves d).quasiMeasurePreserving.ae (completed_phase_error c hl opt)
  have sw := (physical_preserves .horizontal).quasiMeasurePreserving.ae e
  rw [Measure.volume_eq_prod] at sw
  filter_upwards [Measure.ae_ae_of_ae_prod sw] with u hu
  filter_upwards [hu, volume.ae_ne (0 : ℝ), volume.ae_ne L] with x h hx hL
  let p : Point := (x, u)
  have result (f : u ≤ -2 ∨ L + 2 ≤ u) :
      (u ≤ -2 → fullPhase d (complete t L) p = entering L d x) ∧
      (L + 2 ≤ u → fullPhase d (complete t L) p = leaving L d x) := by
    have miss := far_original c opt d (p := p) f
    have off : d.physical p ∉ rect L L := fun hh => by
      obtain ⟨i, hi⟩ := c _ hh
      exact miss i hi
    have z : excessDensity t L (d.physical p) = 0 := by
      simp [excessDensity, indicator_of_notMem (miss _), indicator_of_notMem off]
    obtain ⟨i, hi, _⟩ := c.label hl (d.physical p)
    have b := h d i hi
    change ‖fullPhase d (complete t L) (d.physical.symm (d.physical p)) -
      (d.sectionTile (complete t L i)).verticalPhase (d.physical.symm (d.physical p))‖ ≤
      2 * excessDensity t L (d.physical p) at b
    simp only [z, mul_zero, LinearIsometryEquiv.symm_apply_apply,
      norm_le_zero_iff, sub_eq_zero] at b
    rw [b]
    rcases i with i | ⟨q, j⟩
    · exact (miss i hi).elim
    exact grid_step hl d q j hi hx hL
  exact ⟨fun f => (result (.inl f)).1 f, fun f => (result (.inr f)).2 f⟩

end SquarePacking.SquareCovering.Sharp
