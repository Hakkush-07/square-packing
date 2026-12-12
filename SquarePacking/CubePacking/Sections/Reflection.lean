module

public import SquarePacking.CubePacking.Sections.Caps
public import SquarePacking.CubePacking.Sections.UniformTail
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Interchanging the two walls of the container -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.CubePacking.UnitCube

/-- Central reflection of a unit cube about the center of the side-`s` container.
The intrinsic unit box is centrally symmetric, so the orientation can be kept. -/
def reflect (q : UnitCube) (s : ℝ) : UnitCube := {q with center := (fun _ => s) - q.center}

private def flip (s : ℝ) (p : Point3) : Point3 := (fun _ => s) - p
private def planarFlip (s : ℝ) (p : SquarePacking.Point) : SquarePacking.Point := (s, s) - p

private theorem closedTile_reflect (q : UnitCube) (s : ℝ) :
    (q.reflect s).closedTile = flip s ⁻¹' q.closedTile := by
  ext p
  change p ∈ (q.reflect s).closedTile ↔ flip s p ∈ q.closedTile
  rw [mem_closedTile, mem_closedTile]
  have he : (q.reflect s).coord p = -q.coord (flip s p) := by
    change q.frame (p - ((fun _ => s) - q.center)) = -q.frame (((fun _ => s) - p) - q.center)
    rw [← map_neg]
    congr 1
    abel
  simp [he]

theorem reflect_contained (q : UnitCube) {s : ℝ} (h : q.closedTile ⊆ container s) :
    (q.reflect s).closedTile ⊆ container s := by
  rw [closedTile_reflect]
  intro p hp
  obtain ⟨hl, hu⟩ := h hp
  constructor <;> intro j
  · have hj : s - p j ≤ s := hu j
    change 0 ≤ p j
    linarith
  · have hj : 0 ≤ s - p j := hl j
    change p j ≤ s
    linarith

private theorem sectionAt_reflect (q : UnitCube) (s z : ℝ) :
    (q.reflect s).sectionAt z = planarFlip s ⁻¹' q.sectionAt (s - z) := by
  unfold sectionAt
  rw [closedTile_reflect]
  ext p
  change flip s (atHeight z p) ∈ q.closedTile ↔ atHeight (s - z) (planarFlip s p) ∈ q.closedTile
  have he : flip s (atHeight z p) = atHeight (s - z) (planarFlip s p) := by
    ext j
    fin_cases j <;> rfl
  rw [he]

private theorem square_closedTile_reflect (u : UnitSquare) (s : ℝ) :
    ({u with center := planarFlip s u.center} : UnitSquare).closedTile =
      planarFlip s ⁻¹' u.closedTile := by
  let v : UnitSquare := {u with center := planarFlip s u.center}
  ext p
  have he : v.coord p = -u.coord (planarFlip s p) := by
    ext <;> simp [v, UnitSquare.coord, planarFlip] <;> ring
  let I := Icc (-(1 / 2 : ℝ)) (1 / 2)
  change v.coord p ∈ I ×ˢ I ↔ u.coord (planarFlip s p) ∈ I ×ˢ I
  rw [he]
  change ((-(1/2) ≤ -(u.coord (planarFlip s p)).1 ∧ -(u.coord (planarFlip s p)).1 ≤ 1/2) ∧
    (-(1/2) ≤ -(u.coord (planarFlip s p)).2 ∧ -(u.coord (planarFlip s p)).2 ≤ 1/2)) ↔ _
  constructor <;> rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem containsSquareAt_of_reflect (q : UnitCube) {s z : ℝ}
    (h : (q.reflect s).containsSquareAt z) : q.containsSquareAt (s - z) := by
  obtain ⟨u, hu⟩ := h
  rw [sectionAt_reflect] at hu
  refine ⟨{u with center := planarFlip s u.center}, ?_⟩
  rw [square_closedTile_reflect]
  intro p hp
  have he := hu hp
  change planarFlip s (planarFlip s p) ∈ q.sectionAt (s - z) at he
  simpa [planarFlip] using he

theorem section_area_reflect (q : UnitCube) (s z : ℝ) :
    volume.real ((q.reflect s).sectionAt z) = volume.real (q.sectionAt (s - z)) := by
  rw [sectionAt_reflect]
  have hm : MeasurePreserving (planarFlip s) volume volume :=
    measurePreserving_planar_reflection (s, s)
  exact congrArg ENNReal.toReal
    (hm.measure_preimage (q.measurableSet_sectionAt _).nullMeasurableSet)

theorem upperCap_reflect (q : UnitCube) (s t : ℝ) :
    volume.real ((q.reflect s).upperCap t) = volume.real (q.lowerCap (s - t)) := by
  have hset : (q.reflect s).upperCap t = flip s ⁻¹' q.lowerCap (s - t) := by
    rw [upperCap, closedTile_reflect, lowerCap, preimage_inter]
    ext p
    change (_ ∧ t < p 2) ↔ (_ ∧ s - p 2 < s - t)
    exact and_congr_right fun _ => by constructor <;> intro h <;> linarith
  have hm : MeasurePreserving (flip s) volume volume := volume.measurePreserving_sub_left _
  have hS : MeasurableSet (q.lowerCap (s - t)) :=
    q.isClosed_closedTile.measurableSet.inter
      (measurableSet_lt (measurable_pi_apply 2) measurable_const)
  rw [hset]
  exact congrArg ENNReal.toReal (hm.measure_preimage hS.nullMeasurableSet)

theorem centralScore_reflect (q : UnitCube) (k : ℕ) :
    (q.reflect k).centralScore k = q.centralScore k := by
  have hf : flip k ⁻¹' centralSlab k = centralSlab k := by
    ext p
    change (1 ≤ (k : ℝ) - p 2 ∧ (k : ℝ) - p 2 ≤ (k : ℝ) - 1) ↔ _
    change _ ↔ (1 ≤ p 2 ∧ p 2 ≤ (k : ℝ) - 1)
    constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith
  have hs : MeasurableSet (q.closedTile ∩ centralSlab k) :=
    q.isClosed_closedTile.measurableSet.inter (measurableSet_Icc.preimage (measurable_pi_apply 2))
  have hm : MeasurePreserving (flip k) volume volume := volume.measurePreserving_sub_left _
  have hV : volume.real ((q.reflect k).closedTile ∩ centralSlab k) =
      volume.real (q.closedTile ∩ centralSlab k) := by
    rw [closedTile_reflect, ← hf, ← preimage_inter, hf, measureReal_def, measureReal_def,
      hm.measure_preimage hs.nullMeasurableSet]
  simp only [centralScore, hV, q.section_area_reflect, sub_sub_cancel]
  ring

end SquarePacking.CubePacking.UnitCube
