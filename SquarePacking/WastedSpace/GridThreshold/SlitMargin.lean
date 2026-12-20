module

public import SquarePacking.WastedSpace.GridThreshold.Retention
public import SquarePacking.WastedSpace.GridThreshold.OverlapSections
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The slit loss with one separated coordinate

At most one slit meets a short projection. The hole pays for that cut
and for its contribution to the axial perturbation. The remaining two
cuts are bounded by the full periods of the slits.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.WastedSpace

/-- At least one centre coordinate is at distance at least 1/20 from the
corresponding coordinate of every unit grid centre. -/
def offGridCenter (q : UnitSquare) : Prop :=
  (∀ j : ℤ, 1 / 20 ≤ |q.center.1 - 1 / 2 - j|) ∨
  (∀ j : ℤ, 1 / 20 ≤ |q.center.2 - 1 / 2 - j|)

namespace GridTile

private theorem far_coordinate (q : UnitSquare) (far : offGridCenter q) :
    let z := (positiveTile q).center - ((1 / 2, 1 / 2) : Point)
    (∀ j : ℤ, 1 / 20 ≤ |z.1 - j|) ∨ ∀ j : ℤ, 1 / 20 ≤ |z.2 - j| := by
  unfold positiveTile
  split
  · exact far
  · exact Or.symm far

private theorem no_cut {z a ε : ℝ} (small : a ≤ 1 / 100) (hes : ε ≤ 1 / 200)
    (far : ∀ j : ℤ, 1 / 20 ≤ |z - j|) :
    volume.real (Icc (-a) a ∩ shiftedSlit ε z) = 0 := by
  have e : Icc (-a) a ∩ shiftedSlit ε z = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨⟨lo,hi⟩,hx⟩
    change Int.fract (z + x) < ε at hx
    have h := Int.fract_nonneg (z + x)
    rw [Int.fract] at hx h
    exact (far ⌊z + x⌋).not_gt (abs_lt.mpr ⟨by linarith,by linarith⟩)
  simp [e]

/-- The hole lost to the slits offsets the short cut with a factor 3/2.
Only the two cuts in the long projections are charged to the secant excess. -/
private theorem removed_hole (q : UnitSquare) {ε : ℝ} (he : 0 ≤ ε) (hes : ε ≤ 1 / 200)
    (tilt : 0 < q.inclination) (small : q.inclination ≤ 1 / 100) (far : offGridCenter q) :
    let Q := positiveTile q
    let θ := Q.angle
    let a := (Real.cos θ + Real.sin θ - 1) / 2
    let z := Q.center - ((1 / 2, 1 / 2) : Point)
    let S := (fun u : Point => z + u) ⁻¹' AboveInt.slitSet ε
    3 * slitOverlapLoss ε q ≤ 2 * volume.real (intrinsicBox θ (-a) a (-a) a ∩ S) +
      6 * ε * (1 / Real.cos q.inclination - 1) := by
  intro Q θ a z S
  let c := Real.cos θ
  let s := Real.sin θ
  let b := (1 - c + s) / 2
  let H := intrinsicBox θ (-a) a (-a) a
  let X := intrinsicBox θ a b a (1 - b)
  let Y := intrinsicBox θ a (1 - b) (-b) (-a)
  let L := shiftedSlit ε z.1
  let R := shiftedSlit ε z.2
  let A := volume.real (X ∩ Prod.fst ⁻¹' L)
  let B := volume.real (Y ∩ Prod.snd ⁻¹' R)
  have th : θ = q.inclination := positiveTile_angle q
  have hp : 0 < θ := th ▸ tilt
  have sl : θ ≤ 1 / 100 := th ▸ small
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_gt_three])
  have su : s ≤ 1 / 100 := (Real.sin_le hp.le).trans sl
  have cl : 1 / 2 ≤ c := by
    unfold c; nlinarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have hc : 0 < c := by linarith
  have sc : s ≤ c := by linarith
  have half : s ≤ 1 / 2 := by linarith
  have ax : a ≤ 1 / 100 := by
    change (c + s - 1) / 2 ≤ _
    linarith [show c ≤ 1 from Real.cos_le_one _]
  have fin : volume (H ∩ S) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left (intrinsicBox_finite θ (-a) a (-a) a)
  have x : 3 * A ≤ 2 * volume.real (H ∩ S) := by
    apply (short_cut_area hc hs sc half (measurable_shiftedSlit ε z.1)).trans
    exact mul_le_mul_of_nonneg_left (measureReal_mono
      (fun _ h => ⟨h.1,Or.inl h.2⟩) fin) (by norm_num)
  have y : 3 * B ≤ 2 * volume.real (H ∩ S) := by
    apply (short_cut_area_swap hc hs sc half (measurable_shiftedSlit ε z.2)).trans
    exact mul_le_mul_of_nonneg_left (measureReal_mono
      (fun _ h => ⟨h.1,Or.inr h.2⟩) fin) (by norm_num)
  obtain ⟨loss,u,v⟩ := slitOverlapLoss_cuts q he (by linarith) tilt
  change slitOverlapLoss ε q ≤ A + B + 2 * ((1 - c) / c) * ε at loss
  change A ≤ volume.real (Icc (-a) a ∩ L) * _ at u
  change B ≤ volume.real (Icc (-a) a ∩ R) * _ at v
  have short : 3 * (A + B) ≤ 2 * volume.real (H ∩ S) := by
    rcases far_coordinate q far with f | f
    · have cut : volume.real (Icc (-a) a ∩ L) = 0 := no_cut ax hes f
      rw [cut,zero_mul] at u
      linarith only [y,u]
    · have cut : volume.real (Icc (-a) a ∩ R) = 0 := no_cut ax hes f
      rw [cut,zero_mul] at v
      linarith only [x,v]
  have e : 1 / Real.cos q.inclination - 1 = (1 - c) / c := by
    rw [← th,div_sub_one hc.ne']
  rw [e]
  change 3 * slitOverlapLoss ε q ≤ 2 * volume.real (H ∩ S) + _
  linarith only [short,loss]

/-- Raw masked discrepancy plus the price of the perturbation on the slits. -/
theorem raw_deficit_add_slit_loss (q : UnitSquare) {ε : ℝ} (he : 0 ≤ ε) (hes : ε ≤ 1 / 200)
    (tilt : 0 < q.inclination) (small : q.inclination ≤ 1 / 100) (far : offGridCenter q) :
    (1 - ε) ^ 2 * (1 - ∫ z in q.closedTile, extraSquareTest ε z) +
      100 * ε * slitOverlapLoss ε q ≤ 3 * ε * (1 / Real.cos q.inclination - 1) := by
  let Q := positiveTile q
  let θ := Q.angle
  let a := (Real.cos θ + Real.sin θ - 1) / 2
  let z := Q.center - ((1 / 2, 1 / 2) : Point)
  let S := (fun u : Point => z + u) ⁻¹' AboveInt.slitSet ε
  let H := intrinsicBox θ (-a) a (-a) a
  have th : θ = q.inclination := positiveTile_angle q
  have ap : 0 ≤ a := by
    unfold a; rw [th]
    have hc := Real.cos_pos_of_mem_Ioo (x := q.inclination)
      ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_gt_three]⟩
    have hs := Real.sin_pos_of_pos_of_lt_pi tilt (by linarith [Real.pi_gt_three])
    nlinarith [Real.cos_sq_add_sin_sq q.inclination,mul_pos hc hs]
  have area : volume.real H = 4 * a ^ 2 := by
    unfold H
    rw [intrinsicBox_area θ (-a) a (-a) a
      (by linarith) (by linarith)]
    ring
  have ms : MeasurableSet S := ((measurable_shiftedSlit ε z.1).preimage measurable_fst).union
    ((measurable_shiftedSlit ε z.2).preimage measurable_snd)
  have split := measureReal_sdiff_add_inter (μ := volume) (s := H) ms
    (intrinsicBox_finite θ (-a) a (-a) a)
  have loss : 0 ≤ slitOverlapLoss ε q := add_nonneg measureReal_nonneg measureReal_nonneg
  have raw := raw_dissection q he hes tilt
  change _ = volume.real (H \ S) - 4 * a ^ 2 + slitOverlapLoss ε q at raw
  have bound := removed_hole q he hes tilt small far
  change 3 * slitOverlapLoss ε q ≤ 2 * volume.real (H ∩ S) + _ at bound
  linarith only [raw,area,split,bound,mul_le_mul_of_nonneg_right hes loss]

end GridTile

end SquarePacking.WastedSpace
