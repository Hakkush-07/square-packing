module

public import SquarePacking.WastedSpace.SharpWaste.Gap.WasteBoxes
import Mathlib.Tactic.Linarith

/-! # Window readings away from the high tiles -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Spans Typical ThreeAngles Spans.Joint

variable {ι : Type} {tile : ι → UnitSquare} {δ b B : ℝ}

/-- The condition is local to the smoothed field in the product metric. -/
def lowNear (tile : ι → UnitSquare) (b B : ℝ) (z : Point) :=
  ∀ i, ∀ u ∈ (tile i).openTile, dist z u ≤ B → (tile i).inclination ≤ b

theorem local_reading (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hs : δ ≤ Real.pi / 8) (nb : 0 ≤ b) (bd : b ≤ δ)
    (d : TransportDirection) (z : Point) (low : lowNear tile b 1 (d.physical z)) :
    |sectionAngle tile δ d z| ≤ b := by
  let g := fun q : UnitSquare => if q.inclination ≤ b then signedCap δ q else 0
  have small (q) : |g q| ≤ b := by
    unfold g
    split
    · rename_i h
      rwa [signedCap_eq hs (h.trans bd),q.abs_signedAngle]
    rwa [abs_zero]
  have eq : signedField tile δ (d.physical z) = smoothComponent tile g (d.physical z) := by
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    change tileField tile (signedCap δ ∘ tile) y * angleKernel (d.physical z - y) =
      tileField tile (g ∘ tile) y * angleKernel (d.physical z - y)
    by_cases nz : angleKernel (d.physical z - y) = 0
    · rw [nz,mul_zero,mul_zero]
    by_cases exists' : ∃ i, y ∈ (tile i).openTile
    · obtain ⟨i,hi⟩ := exists'
      have near : dist (d.physical z) y ≤ 1 := by
        rw [dist_eq_norm,← d.physical.symm.norm_map,Prod.norm_def,max_le_iff]
        simp only [Real.norm_eq_abs]
        exact ⟨(kernel_small nz d).1.trans (by norm_num),
          (kernel_small nz d).2.trans (by norm_num)⟩
      rw [tileField_of_mem tile hd _ hi,tileField_of_mem tile hd _ hi]
      simp only [Function.comp_apply,g,ite_eq_left (low i y hi near)]
    rw [tileField_of_outside tile _ (not_exists.mp exists'),
      tileField_of_outside tile _ (not_exists.mp exists')]
  rw [sectionAngle,eq,abs_mul,show |-d.sign| = 1 by
    cases d <;> norm_num [TransportDirection.sign],one_mul]
  exact (smoothComponent_regular hd nb small).2 _

variable {Q : Tube tile δ} {R : Work} {ρ η κ H J : ℝ} {z : Point}

/-- Bound all the means used by a patched profile at one live section.
Both interpolation endpoints are included. -/
theorem nearby_means (r : Q.Ready R ρ η κ J H)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (slow : 2 * δ ≤ 1)
    (nb : 0 ≤ b) (bd : b ≤ δ) (ht : z.2 ∈ Icc R.first R.last) (hz : z.1 ∈ strip Q z.2)
    (width : Q.width z.2 ≤ B) (low : lowNear tile b (B + 2) (Q.d.physical z)) :
    ∀ t, |t - z.2| ≤ 1 / 4 → |Q.mean t| ≤ b := by
  intro t near
  have speed (y) := (Q.speed hd hp hs y).trans slow
  have move := (Q.F.lipschitz_trajectory (L := 1) (fun y => by
    simpa [Real.norm_eq_abs] using speed y) Q.a).dist_le_mul t z.2
  simp only [NNReal.coe_one,one_mul,Real.dist_eq] at move
  let f := fun x => sectionAngle tile δ Q.d (Q.F.position t Q.a + x,t)
  have cf : Continuous f := (sectionAngle_smooth hd hp Q.d).continuous.comp
    ((continuous_const.add continuous_id).prodMk continuous_const)
  change |weightedMean Q.w Q.D Q.M f| ≤ b
  rw [← sub_zero (weightedMean ..)]
  apply r.weight.toSectionWeight.error cf
  intro x hx
  rw [sub_zero]
  apply local_reading hd hs nb bd
  intro i y hy dy
  apply low i y hy
  apply (dist_triangle _ (Q.d.physical (Q.F.position t Q.a + x,t)) _).trans
  have size := r.room z.2 (extends_time r ht)
  have close : dist z (Q.F.position t Q.a + x,t) ≤ B + 1 := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
    unfold Tube.width at width size
    have m := abs_le.mp (move.trans near)
    constructor
    · apply abs_le.mpr
      constructor <;> linarith only [m.1,m.2,hx.1,hx.2,hz.1,hz.2,width,size]
    rw [abs_sub_comm]
    linarith only [near,r.wide,width,size]
  rw [Q.d.physical.isometry.dist_eq]
  linarith only [close,dy]

/-- Patching leaves the discrepancy within three low tilts of its
zero-input value. This works for arbitrary launch slopes. -/
theorem patched_low (Q : Tube tile δ) (R : Work) (t : ℝ)
    (small : ∀ u, |u - t| ≤ 1 / 4 → |Q.mean u| ≤ b) :
    |patched R.centers Q.discrepancy t - (|0 - Q.slope|)| ≤ 3 * b := by
  have step (u) (hu : |u - t| ≤ 1 / 4) : |Q.discrepancy u - (|0 - Q.slope|)| ≤ b := by
    apply (abs_abs_sub_abs_le ..).trans
    rw [sub_sub_sub_cancel_right,sub_zero]
    exact small u hu
  have st := step t (by norm_num)
  unfold patched
  split
  case isFalse => linarith [abs_nonneg (Q.discrepancy t - |0 - Q.slope|)]
  case isTrue h =>
    let l := h.choose - 1 / 8
    let r := h.choose + 1 / 8
    have a : l ≤ t := h.choose_spec.2.1
    have d : t ≤ r := h.choose_spec.2.2
    have lr : l < r := by unfold l r; linarith
    have size : r - l = 1 / 4 := by unfold l r; ring
    have e (u) (hu : u ∈ Icc l r) : |Q.discrepancy u - Q.discrepancy t| ≤ 2 * b := by
      have s := step u (abs_le.mpr (by constructor <;> linarith [hu.1,hu.2]))
      linarith only [s,st,abs_sub_le (Q.discrepancy u) |0 - Q.slope| (Q.discrepancy t),
        abs_sub_comm (Q.discrepancy t) |0 - Q.slope|]
    have err := interpolate_error lr ⟨a,d⟩ (e l ⟨le_rfl,lr.le⟩) (e r ⟨lr.le,le_rfl⟩)
    exact (abs_sub_le _ (Q.discrepancy t) _).trans
      ((add_le_add err st).trans_eq (by ring))

end SquarePacking.WastedSpace.SharpWaste.Gap
