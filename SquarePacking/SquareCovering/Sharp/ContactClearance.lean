module

public import SquarePacking.SquareCovering.Sharp.CoverSeparation
public import SquarePacking.WastedSpace.SharpWaste.Charging.GapExclusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # No third tile at a trimmed contact in a covering -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

abbrev BoardIndex (n : ℕ) := Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ ρ η κ τ : ℝ}
    {d : TransportDirection} {p z : Point} {x y w : ℝ}
    {i j : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))}
variable {k : Contact (BoardIndex n)}

theorem section_inclination (d : TransportDirection) (a : UnitSquare) :
    (d.sectionTile a).inclination ≤ a.inclination := by
  rw [UnitSquare.inclination_eq_orientationDist]
  exact (orientationDist_le_abs_sub _ _).trans_eq (by rw [sub_zero, d.abs_sectionTile_angle])

/-- A test on a fixed neighborhood, in transverse and normal coordinates. -/
structure Quiet (t : Fin n → UnitSquare) (L : ℝ) (d : TransportDirection) (z : Point)
    (η : ℝ) : Prop where
  small : (localMass t L 12 (d.physical z)).toReal < (η / 32) * (η / 32)
  flat : ∀ i p, p ∈ box z 2 → p ∈ (d.sectionTile (complete t L i)).closedTile →
    (complete t L i).inclination ≤ η / 64

theorem Quiet.separation (q : Quiet t L d z η) (hl : 0 ≤ L) (pe : 0 < η)
    (ne : i ≠ j) (hi : (complete t L i).inclination ≤ η / 64)
    (hj : (complete t L j).inclination ≤ η / 64)
    (near : (d.sectionTile (complete t L i)).center ∈ box z 4) :
    let a := (d.sectionTile (complete t L i)).center
    let b := (d.sectionTile (complete t L j)).center
    1 - η / 16 ≤ |b.1 - a.1| ∨ 1 - η / 16 ≤ |b.2 - a.2| := by
  apply cover_separation hl ne (by positivity) (by positivity) (by linarith : η / 64 ≤ η / 16 / 4)
    (by linarith) ((section_inclination d _).trans hi) ((section_inclination d _).trans hj) near
  convert q.small using 1
  ring

/-- The closed region between the two faces is private to this pair.
The definition does not presuppose which face is higher. -/
def Isolated {ι : Type*} (tile : ι → UnitSquare) (η : ℝ) (K : Contact ι) :=
  ∀ p, K.contains tile η p → ∀ i, p ∈ (tile i).closedTile → i = K.lower ∨ i = K.upper

theorem Quiet.isolated (hl : 0 ≤ L) (q : Quiet t L k.normal z η)
    (atFace : k.nearFace (complete t L) (k.normal.physical z))
    (valid : k.Valid (complete t L) η x w) : Isolated (complete t L) η k := by
  intro p inside i hit
  let a := k.low (complete t L)
  let b := k.high (complete t L)
  let u := k.normal.physical.symm p
  let r := k.normal.sectionTile (complete t L i)
  have h : InteriorGap a b η u := inside
  have m : u ∈ r.closedTile := by
    simpa only [r, u, TransportDirection.closedTile_sectionTile, mem_preimage,
      LinearIsometryEquiv.apply_symm_apply] using hit
  simp only [Contact.nearFace, LinearIsometryEquiv.symm_apply_apply] at atFace
  have fx : |z.1 - a.center.1| ≤ 1 := atFace.1
  have fy : |z.2 - a.center.2 - 1 / 2| ≤ 3 / 200 := atFace.2
  have pe := h.pos
  have sm := h.small
  have near : u ∈ box z 2 := mem_box_iff.mpr
    ⟨abs_le.mpr (by constructor <;> linarith [abs_le.mp h.xa, abs_le.mp fx]),
     abs_le.mpr (by constructor <;> linarith [abs_le.mp h.ya, abs_le.mp fy])⟩
  have ni := q.flat i u near m
  obtain ⟨rx, ry⟩ := tile_extent (q := r) ((section_inclination _ _).trans ni) m
  have ci : r.center ∈ box z 4 := by
    obtain ⟨ux,uy⟩ := mem_box_iff.mp near
    exact mem_box_iff.mpr ⟨abs_le.mpr (by constructor <;> linarith [abs_le.mp ux, abs_le.mp rx]),
      abs_le.mpr (by constructor <;> linarith [abs_le.mp uy, abs_le.mp ry])⟩
  have trim := valid.segment.safe x ⟨by linarith [valid.segment.length],
    by linarith [valid.segment.length]⟩
  have lo := trim.lower
  have hi := trim.upper
  rw [Contact.low, TransportDirection.abs_sectionTile_angle] at lo
  rw [Contact.high, TransportDirection.abs_sectionTile_angle] at hi
  by_contra! bad
  have lower : 1 - η / 16 ≤ |a.center.2 - r.center.2| :=
    (q.separation hl pe bad.1 ni lo ci).resolve_left
      (not_le.mpr (show |a.center.1 - r.center.1| < 1 - η / 16 by
        apply abs_lt.mpr; constructor <;> linarith [abs_le.mp h.xa, abs_le.mp rx]))
  have upper : 1 - η / 16 ≤ |b.center.2 - r.center.2| :=
    (q.separation hl pe bad.2 ni hi ci).resolve_left
      (not_le.mpr (show |b.center.1 - r.center.1| < 1 - η / 16 by
        apply abs_lt.mpr; constructor <;> linarith [abs_le.mp h.xb, abs_le.mp rx]))
  rcases le_abs.mp lower with l | l <;> rcases le_abs.mp upper with v | v <;>
    linarith only [sm, pe, l, v, abs_le.mp h.ya, abs_le.mp h.yb, abs_le.mp ry]

end SquarePacking.SquareCovering.Sharp
