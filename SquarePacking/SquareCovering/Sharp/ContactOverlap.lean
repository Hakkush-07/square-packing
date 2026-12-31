module

public import SquarePacking.SquareCovering.Sharp.ContactClearance
public import SquarePacking.WastedSpace.SharpWaste.Charging.LongCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact double coverage and the cost of a jump on a trimmed segment -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {ι : Type*} {tile : ι → UnitSquare} {k m : Contact ι}
    {η x w δ : ℝ} {p : Point}

/-- In a covering the lower tile's top face lies above the upper tile's
bottom face on the trimmed overlap. The packing thickness has opposite sign. -/
def intersectionStrip (k : Contact ι) (tile : ι → UnitSquare) (x w : ℝ) :=
  k.normal.physical.symm ⁻¹' regionBetween (face (k.high tile) (-(1 / 2)))
    (face (k.low tile) (1 / 2)) (band x w)

theorem measurable_strip (k : Contact ι) (tile : ι → UnitSquare) (x w : ℝ) :
    MeasurableSet (intersectionStrip k tile x w) :=
  (measurableSet_regionBetween (continuous_face _ _).measurable
    (continuous_face _ _).measurable measurableSet_Icc).preimage
      k.normal.physical.symm.continuous.measurable

def PlaneCover (tile : ι → UnitSquare) := ∀ p, ∃ i, p ∈ (tile i).closedTile

theorem completed_cover {n : ℕ} {t : Fin n → UnitSquare} {L : ℝ}
    (c : Covers t (rect L L)) (hl : 0 ≤ L) : PlaneCover (complete t L) := by
  intro p
  obtain ⟨i, h, _⟩ := c.label hl p
  exact ⟨i, h⟩

theorem Isolated.order (q : Isolated tile η k) (cover : PlaneCover tile)
    (D : k.Valid tile η x w) {u : ℝ} (hu : u ∈ band x w) :
    face (k.high tile) (-(1 / 2)) u ≤ face (k.low tile) (1 / 2) u := by
  by_contra! bad
  obtain ⟨v, lo, hi⟩ := exists_between bad
  obtain ⟨z, a, b⟩ := (D.segment.safe u hu).gap lo hi
  obtain ⟨i, m⟩ := cover (k.normal.physical (u, v))
  have near : k.contains tile η (k.normal.physical (u, v)) := by
    rw [Contact.contains, LinearIsometryEquiv.symm_apply_apply]
    exact z
  have hit : (u, v) ∈ (k.normal.sectionTile (tile i)).closedTile := by
    rwa [TransportDirection.closedTile_sectionTile]
  rcases q _ near i m with rfl | rfl
  · exact a hit
  exact b hit

theorem strip_pair (D : k.Valid tile η x w) (hp : p ∈ intersectionStrip k tile x w) :
    k.contains tile η p ∧ p ∈ (tile k.lower).openTile ∧ p ∈ (tile k.upper).openTile := by
  let u := k.normal.physical.symm p
  have h := D.segment.safe u.1 hp.1
  obtain ⟨l, r⟩ := h.heights (y := u.2) (mem_uIcc.mpr (Or.inr ⟨hp.2.1.le, hp.2.2.le⟩))
  have tilt (a : UnitSquare) (ha : |a.angle| ≤ η / 64) : a.inclination ≤ η / 16 := by
    rw [UnitSquare.inclination_eq_orientationDist]
    exact (orientationDist_le_abs_sub _ _).trans (by rw [sub_zero]; linarith [h.pos])
  refine ⟨⟨h.pos, h.small, tilt _ h.lower, tilt _ h.upper, h.xa, h.xb, l, r⟩, ?_⟩
  have a := h.overlap (y := u.2) hp.2.1 hp.2.2
  simpa only [Contact.low, Contact.high, TransportDirection.openTile_sectionTile, mem_preimage,
    u, Prod.mk.eta, LinearIsometryEquiv.apply_symm_apply] using a

theorem Isolated.exact_pair (q : Isolated tile η k) (D : k.Valid tile η x w)
    (hp : p ∈ intersectionStrip k tile x w) (i : ι) :
    p ∈ (tile i).closedTile ↔ i = k.lower ∨ i = k.upper := by
  obtain ⟨near, a, b⟩ := strip_pair D hp
  refine ⟨q p near i, ?_⟩
  rintro (rfl | rfl)
  · exact (tile _).openTile_subset_closedTile a
  exact (tile _).openTile_subset_closedTile b

theorem Isolated.volume_eq (q : Isolated tile η k) (cover : PlaneCover tile)
    (D : k.Valid tile η x w) :
    volume (intersectionStrip k tile x w) = ENNReal.ofReal (-k.area tile x w) := by
  have eq : ⇑k.normal.physical.symm = k.normal.physical := by cases k.normal <;> rfl
  rw [intersectionStrip, eq, k.normal.volume_preimage_physical, band,
    Measure.volume_eq_prod, volume_regionBetween_eq_integral
      (continuous_face _ _).continuousOn.integrableOn_Icc
      (continuous_face _ _).continuousOn.integrableOn_Icc measurableSet_Icc
      (fun _ hu => q.order cover D hu)]
  rw [Contact.area, ← midpoint_area _ _ D.segment.length.le, ← integral_neg]
  simp only [band, thickness, neg_sub, Pi.sub_apply]

theorem Isolated.slope (q : Isolated tile η k) (cover : PlaneCover tile)
    (D : k.Valid tile η x w) :
    w * |Real.tan (k.high tile).angle - Real.tan (k.low tile).angle| ≤
      2 * -thickness (k.low tile) (k.high tile) x := by
  have h (u) (hu : u ∈ band x w) : thickness (k.low tile) (k.high tile) u ≤ 0 :=
    sub_nonpos.mpr (q.order cover D hu)
  have hw := D.segment.length
  have lo := h (x - w / 2) ⟨le_rfl, by linarith⟩
  have hi := h (x + w / 2) ⟨by linarith, le_rfl⟩
  rw [thickness_affine _ _ _ x] at lo hi
  rw [← abs_of_pos hw, ← abs_mul]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Isolated.jump (q : Isolated tile η k) (cover : PlaneCover tile)
    (D : k.Valid tile η x w) (δ : ℝ) :
    w ^ 2 * k.jump tile δ ≤ 2 * -k.area tile x w := by
  have seg := D.segment
  have trim := seg.safe x ⟨by linarith [seg.length], by linarith [seg.length]⟩
  have ha := trim.lower
  have hb := trim.upper
  rw [Contact.low, TransportDirection.abs_sectionTile_angle] at ha
  rw [Contact.high, TransportDirection.abs_sectionTile_angle] at hb
  have le := cap_jump (a := tile k.lower) (b := tile k.upper)
    (by linarith [trim.small, Real.two_le_pi]) (by linarith [trim.small, Real.two_le_pi])
    δ k.normal
  have h := (mul_le_mul_of_nonneg_left le seg.length.le).trans (q.slope cover D)
  unfold Contact.jump Contact.area
  linarith only [mul_le_mul_of_nonneg_left h seg.length.le]

end SquarePacking.SquareCovering.Sharp
