module

public import SquarePacking.SquareCovering.Sharp.LocalMass
public import SquarePacking.WastedSpace.SharpWaste.Charging.GapFamily
public import SquarePacking.WastedSpace.SharpWaste.BoxWaste
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Separating two nearly upright centers by the area of their common core -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ ρ η κ τ : ℝ}
    {d : TransportDirection} {p z : Point} {x y w : ℝ}
    {i j : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))}

/-- A rectangle in two open tiles lies in the original excess, including
when one index belongs to an exterior grid. -/
theorem overlap_in_box (hl : 0 ≤ L) (ne : i ≠ j) {V : Set Point}
    (inBox : V ⊆ box z 5)
    (hi : V ⊆ (d.sectionTile (complete t L i)).openTile)
    (hj : V ⊆ (d.sectionTile (complete t L j)).openTile) :
    volume V ≤ localMass t L 12 (d.physical z) := by
  apply le_trans _ (exceptional_le_mass t L 12 (d.physical z))
  rw [localWaste, ← d.volume_preimage_physical (disk _ _ ∩ _)]
  apply measure_mono
  intro p hp
  have bound := mem_box_iff.mp (inBox hp)
  have hit (k) (h : V ⊆ (d.sectionTile (complete t L k)).openTile) :
      d.physical p ∈ (complete t L k).openTile := by
    have m := h hp
    rwa [d.openTile_sectionTile, mem_preimage] at m
  refine ⟨?_, complete_overlaps t hl ne ⟨hit i hi, hit j hj⟩⟩
  let e := Complex.equivRealProdCLM.symm
  change dist (e (d.physical p)) (e (d.physical z)) < 12
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  change |(d.physical p).1 - (d.physical z).1| + |(d.physical p).2 - (d.physical z).2| < 12
  cases d
  · exact (add_le_add bound.1 bound.2).trans_lt (by norm_num)
  exact (add_le_add bound.2 bound.1).trans_lt (by norm_num)

private theorem inner_interval {a b c u : ℝ} (h : |b - a| < 1 - u)
    (m : c ∈ Ioo ((a + b) / 2 - u / 4) ((a + b) / 2 + u / 4)) :
    |c - a| < 1 / 2 - u / 4 ∧ |c - b| < 1 / 2 - u / 4 := by
  constructor <;> apply abs_lt.mpr <;> constructor <;> linarith [m.1, m.2, abs_lt.mp h]

/-- Asymmetric margins allow a pitch estimate linear in the local excess
when the overlap length in the transverse direction is bounded below. -/
theorem cover_separation (hl : 0 ≤ L) (ne : i ≠ j) {u v h : ℝ}
    (hu : 0 < u) (_hv : 0 < v) (a : h ≤ u / 4) (b : h ≤ v / 4)
    (hi : (d.sectionTile (complete t L i)).inclination ≤ h)
    (hj : (d.sectionTile (complete t L j)).inclination ≤ h)
    (near : (d.sectionTile (complete t L i)).center ∈ box z 4)
    (tiny : (localMass t L 12 (d.physical z)).toReal < (u / 2) * (v / 2)) :
    let A := (d.sectionTile (complete t L i)).center
    let B := (d.sectionTile (complete t L j)).center
    1 - u ≤ |B.1 - A.1| ∨ 1 - v ≤ |B.2 - A.2| := by
  intro A B
  by_contra! bad
  let I (a b r : ℝ) := Ioo ((a + b) / 2 - r / 4) ((a + b) / 2 + r / 4)
  let V := I A.1 B.1 u ×ˢ I A.2 B.2 v
  have core (p : Point) (hp : p ∈ V) :
      (|p.1 - A.1| < 1 / 2 - h ∧ |p.2 - A.2| < 1 / 2 - h) ∧
      (|p.1 - B.1| < 1 / 2 - h ∧ |p.2 - B.2| < 1 / 2 - h) := by
    obtain ⟨ax,bx⟩ := inner_interval bad.1 hp.1
    obtain ⟨ay,by'⟩ := inner_interval bad.2 hp.2
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have sub : V ⊆ box z 5 := by
    intro p hp
    have hn := (UnitSquare.inclination_nonneg _).trans hi
    have bound : A ∈ box z 4 := near
    obtain ⟨x,y⟩ := mem_box_iff.mp bound
    obtain ⟨r,s⟩ := (core p hp).1
    exact mem_box_iff.mpr ⟨(abs_sub_le _ A.1 _).trans (by linarith),
      (abs_sub_le _ A.2 _).trans (by linarith)⟩
  have le := overlap_in_box hl ne sub
    (fun p hp => tile_core hi (core p hp).1.1 (core p hp).1.2)
    (fun p hp => tile_core hj (core p hp).2.1 (core p hp).2.2)
  have eq (x y r : ℝ) : volume (I x y r) = ENNReal.ofReal (r / 2) := by
    unfold I
    rw [Real.volume_Ioo]
    congr 1
    ring
  unfold V at le
  rw [Measure.volume_eq_prod, Measure.prod_prod, eq, eq,
    ← ENNReal.ofReal_mul (by positivity)] at le
  exact tiny.not_ge ((ENNReal.ofReal_le_iff_le_toReal (localMass_ne_top _ _ _ _)).mp le)

end SquarePacking.SquareCovering.Sharp
