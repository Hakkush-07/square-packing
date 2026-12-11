module

public import SquarePacking.CubePacking.Asymptotics.FaceFlux
public import SquarePacking.CubePacking.Asymptotics.ChordPrism
import Mathlib.MeasureTheory.Group.Prod

/-! # The volume of complete chords through an oriented cube

Shearing intrinsic coordinates along the physical vertical takes the complete
chords to a rectangular box. The two transverse widths can vanish when two
intrinsic normals tie for the largest vertical component. -/

public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.HypercubePacking.UnitCube

private def drift (q : UnitCube 3) (j : Fin 3) (k : Fin 2) : ℝ :=
  q.heightRow 0 (j.succAbove k) / q.heightRow 0 j

private def chordChart (q : UnitCube 3) (j : Fin 3) (p : Point 3) : ℝ × Point 2 :=
  (q.coord p j, fun k => q.coord p (j.succAbove k) - q.coord p j * q.drift j k)

private theorem measurePreserving_chordChart (q : UnitCube 3) (j : Fin 3) :
    MeasurePreserving (q.chordChart j) := by
  let w (t : ℝ) : Point 2 := fun k => t * q.drift j k
  have hs : MeasurePreserving (fun b : ℝ × Point 2 => (b.1, b.2 - w b.1)) := by
    apply (MeasurePreserving.id volume).skew_product (g := fun t z => z - w t)
    · change Measurable (fun b : ℝ × Point 2 => fun k => b.2 k - b.1 * q.drift j k)
      fun_prop
    · exact Filter.Eventually.of_forall fun t => (measurePreserving_sub_right volume (w t)).map_eq
  exact hs.comp ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j).comp
    q.measurePreserving_coord)

/-- The entry or exit point on the extended plane with intrinsic coordinate z.
The displacement is along the physical vertical. -/
def chordEndpoint (q : UnitCube 3) (j : Fin 3) (p : Point 3) (z : ℝ) : Point 3 :=
  p + ((z - q.coord p j) / q.heightRow 0 j) • Pi.single 0 1

theorem coord_chordEndpoint (q : UnitCube 3) {j : Fin 3} (hj : q.heightRow 0 j ≠ 0)
    (p : Point 3) (z : ℝ) : q.coord (q.chordEndpoint j p z) j = z := by
  rw [chordEndpoint, q.coord_add_smul]
  change q.coord p j + (z - q.coord p j) / q.heightRow 0 j * q.heightRow 0 j = z
  rw [div_mul_cancel₀ _ hj]
  ring

private theorem coord_chordEndpoint_transverse (q : UnitCube 3) (j : Fin 3)
    (p : Point 3) (z : ℝ) (k : Fin 2) :
    q.coord (q.chordEndpoint j p z) (j.succAbove k) =
      (q.chordChart j p).2 k + z * q.drift j k := by
  rw [chordEndpoint, q.coord_add_smul]
  change q.coord p (j.succAbove k) + (z - q.coord p j) / q.heightRow 0 j *
    q.heightRow 0 (j.succAbove k) = _
  dsimp [chordChart, drift]
  ring

/-- The part of a cube swept out by lines that cross the interiors of both dominant
faces. Boundaries may be discarded when computing volume. -/
def completeChordRegion (q : UnitCube 3) (j : Fin 3) : Set (Point 3) :=
  {p | |q.coord p j| < 1 / 2 ∧ ∀ k : Fin 2,
    |q.coord (q.chordEndpoint j p (-(1 / 2))) (j.succAbove k)| < 1 / 2 ∧
    |q.coord (q.chordEndpoint j p (1 / 2)) (j.succAbove k)| < 1 / 2}

private theorem end_intervals (u b : ℝ) :
    (|u + (-(1 / 2)) * b| < 1 / 2 ∧ |u + (1 / 2) * b| < 1 / 2) ↔
      u ∈ Ioo (-((1 - |b|) / 2)) ((1 - |b|) / 2) := by
  rw [abs_lt, abs_lt, mem_Ioo]
  rcases le_or_gt 0 b with hb | hb
  · rw [abs_of_nonneg hb]
    constructor <;> intro h <;> rcases h with ⟨h₁, h₂⟩ <;> constructor <;>
      (try constructor) <;> linarith [h₁, h₂]
  · rw [abs_of_neg hb]
    constructor <;> intro h <;> rcases h with ⟨h₁, h₂⟩ <;> constructor <;>
      (try constructor) <;> linarith [h₁, h₂]

private theorem completeChordRegion_eq (q : UnitCube 3) (j : Fin 3) :
    q.completeChordRegion j = q.chordChart j ⁻¹'
      (Ioo (-(1 / 2 : ℝ)) (1 / 2) ×ˢ univ.pi (fun k =>
        Ioo (-((1 - |q.drift j k|) / 2)) ((1 - |q.drift j k|) / 2))) := by
  ext p
  simp only [completeChordRegion, mem_ofPred_eq, mem_preimage, mem_prod, mem_univ_pi,
    q.coord_chordEndpoint_transverse, end_intervals]
  exact and_congr_left' abs_lt

theorem measurableSet_completeChordRegion (q : UnitCube 3) (j : Fin 3) :
    MeasurableSet (q.completeChordRegion j) := by
  rw [q.completeChordRegion_eq]
  exact (measurableSet_Ioo.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)).preimage
    (q.measurePreserving_chordChart j).measurable

theorem completeChordRegion_subset_openTile (q : UnitCube 3) (j : Fin 3) :
    q.completeChordRegion j ⊆ q.openTile := by
  intro p hp
  have hmain : |q.coord p j| < 1 / 2 := hp.1
  rw [q.completeChordRegion_eq] at hp
  apply mem_openTile.mpr
  intro l
  refine Fin.succAboveCases j hmain (fun k => ?_) l
  have hwidth : |(q.chordChart j p).2 k| < (1 - |q.drift j k|) / 2 :=
    abs_lt.mpr (mem_univ_pi.mp hp.2 k)
  have hcoord : q.coord p (j.succAbove k) =
      (q.chordChart j p).2 k + q.coord p j * q.drift j k := by
    dsimp only [chordChart]
    ring
  rw [hcoord]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul]
  linarith only [hwidth, mul_le_mul_of_nonneg_right hmain.le (abs_nonneg (q.drift j k))]

/-- The height of each complete chord is the reciprocal of the dominant component. -/
theorem completeChord_height (q : UnitCube 3) (j : Fin 3) (p : Point 3) :
    |q.chordEndpoint j p (1 / 2) 0 - q.chordEndpoint j p (-(1 / 2)) 0| =
      1 / |q.heightRow 0 j| := by
  let e : Point 3 := Pi.single 0 1
  change |(p 0 + ((1 / 2 - q.coord p j) / q.heightRow 0 j) * e 0) -
    (p 0 + ((-(1 / 2) - q.coord p j) / q.heightRow 0 j) * e 0)| = _
  dsimp only [e]
  simp only [Pi.single_eq_same, mul_one]
  rw [show p 0 + (1 / 2 - q.coord p j) / q.heightRow 0 j -
      (p 0 + (-(1 / 2) - q.coord p j) / q.heightRow 0 j) = 1 / q.heightRow 0 j by ring,
    abs_div, abs_one]

/-- The complete-chord volume is the product (1-b/a)(1-c/a) for a dominant
component of magnitude a and transverse components of magnitudes b and c. -/
theorem volumeReal_completeChordRegion (q : UnitCube 3) :
    let j := q.dominantNormal 0
    volume.real (q.completeChordRegion j) =
      ∏ k : Fin 2, (1 - |q.heightRow 0 (j.succAbove k)| / |q.heightRow 0 j|) := by
  let j := q.dominantNormal 0
  have ha : 0 < |q.heightRow 0 j| := abs_pos.mpr (q.dominantNormal_ne_zero 0)
  have hwidth (k : Fin 2) : 0 ≤ 1 - |q.drift j k| := by
    rw [drift, abs_div]
    exact sub_nonneg.mpr ((div_le_one ha).mpr (q.le_dominantNormal 0 _))
  change volume.real (q.completeChordRegion j) = _
  rw [measureReal_def, q.completeChordRegion_eq, (q.measurePreserving_chordChart j).measure_preimage
    (measurableSet_Ioo.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Ioo,
    Real.volume_pi_Ioo_toReal (fun k => by linarith only [hwidth k])]
  norm_num [drift, abs_div, j]

/-- The transverse points on lines which actually cross both dominant faces. -/
def completeChordFootprint (q : UnitCube 3) (j : Fin 3) : Set (Point 2) :=
  {w | ∃ t : ℝ, Fin.cons t w ∈ q.completeChordRegion j}

private def transverseWindow (q : UnitCube 3) (j : Fin 3) : Set (Point 2) :=
  univ.pi fun k => Ioo (-((1 - |q.drift j k|) / 2)) ((1 - |q.drift j k|) / 2)

private theorem chart_vertical (q : UnitCube 3) {j : Fin 3} (hj : q.heightRow 0 j ≠ 0)
    (w : Point 2) (t : ℝ) :
    (q.chordChart j (Fin.cons t w)).2 = (q.chordChart j (Fin.cons 0 w)).2 := by
  funext k
  dsimp only [chordChart, drift]
  rw [q.coord_vertical w t, q.coord_vertical w t]
  field_simp
  ring

private theorem fiber_membership (q : UnitCube 3) {j : Fin 3} (hj : q.heightRow 0 j ≠ 0)
    (w : Point 2) (t : ℝ) : Fin.cons t w ∈ q.completeChordRegion j ↔
    |q.coord (Fin.cons 0 w) j + t * q.heightRow 0 j| < 1 / 2 ∧
      (q.chordChart j (Fin.cons 0 w)).2 ∈ q.transverseWindow j := by
  rw [q.completeChordRegion_eq]
  change (_ ∧ _) ↔ _
  rw [q.chart_vertical hj w t]
  change (q.coord (Fin.cons t w) j ∈ Ioo _ _ ∧ _) ↔ _
  rw [q.coord_vertical w t, abs_lt]
  rfl

private theorem footprint_eq (q : UnitCube 3) {j : Fin 3} (hj : q.heightRow 0 j ≠ 0) :
    q.completeChordFootprint j =
      (fun w => (q.chordChart j (Fin.cons 0 w)).2) ⁻¹' q.transverseWindow j := by
  ext w
  constructor
  · rintro ⟨t, ht⟩
    exact ((q.fiber_membership hj w t).mp ht).2
  · intro hw
    refine ⟨-q.coord (Fin.cons 0 w) j / q.heightRow 0 j, (q.fiber_membership hj w _).mpr ⟨?_, hw⟩⟩
    rw [div_mul_cancel₀ _ hj, add_neg_cancel, abs_zero]
    norm_num

theorem measurableSet_completeChordFootprint (q : UnitCube 3) {j : Fin 3}
    (hj : q.heightRow 0 j ≠ 0) :
    MeasurableSet (q.completeChordFootprint j) := by
  rw [q.footprint_eq hj]
  apply (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).preimage
  exact (measurable_snd.comp (q.measurePreserving_chordChart j).measurable).comp
    (measurePreserving_verticalCoordinates.measurable.comp (measurable_const.prodMk measurable_id))

private theorem volume_affine_interval (c h : ℝ) (hh : h ≠ 0) :
    volume {t : ℝ | |c + t * h| < 1 / 2} = ENNReal.ofReal (1 / |h|) := by
  have ha := abs_pos.mpr hh
  let z := -c / h
  let r := (1 / 2) / |h|
  have hz : z * h = -c := div_mul_cancel₀ _ hh
  have hs : {t : ℝ | |c + t * h| < 1 / 2} = Ioo (z - r) (z + r) := by
    apply Set.ext
    intro t
    change |c + t * h| < 1 / 2 ↔ z - r < t ∧ t < z + r
    rw [show c + t * h = (t - z) * h by rw [sub_mul, hz]; ring, abs_mul, ← lt_div_iff₀ ha, abs_lt]
    change (-r < t - z ∧ t - z < r) ↔ _
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]
  rw [hs, Real.volume_Ioo]
  congr 1
  dsimp only [r]
  ring

theorem completeChord_fiber_volume (q : UnitCube 3) {j : Fin 3} (hj : q.heightRow 0 j ≠ 0)
    {w : Point 2} (hw : w ∈ q.completeChordFootprint j) :
    volume {t : ℝ | Fin.cons t w ∈ q.completeChordRegion j} =
      ENNReal.ofReal (1 / |q.heightRow 0 j|) := by
  rw [q.footprint_eq hj] at hw
  have hwindow : (q.chordChart j (Fin.cons 0 w)).2 ∈ q.transverseWindow j := hw
  simp only [q.fiber_membership hj, hwindow, and_true]
  exact volume_affine_interval _ _ hj

/-- The transverse projection area is the complete-chord volume times the dominant
component a. This gives the factor a in the paper's formula for J. -/
theorem area_completeChordFootprint (q : UnitCube 3) {j : Fin 3} (hj : q.heightRow 0 j ≠ 0) :
    volume.real (q.completeChordFootprint j) =
      |q.heightRow 0 j| * volume.real (q.completeChordRegion j) := by
  classical
  have hm := q.measurableSet_completeChordRegion j
  let f (v : ℝ × Point 2) : Point 3 := Fin.cons v.1 v.2
  have hf : MeasurePreserving f := measurePreserving_verticalCoordinates
  have hvol : volume (q.completeChordRegion j) =
      ENNReal.ofReal (1 / |q.heightRow 0 j|) * volume (q.completeChordFootprint j) := by
    rw [← hf.measure_preimage hm.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_apply_symm (hm.preimage hf.measurable),
      ← lintegral_indicator_const (q.measurableSet_completeChordFootprint hj)]
    apply lintegral_congr
    intro w
    change volume {t : ℝ | Fin.cons t w ∈ q.completeChordRegion j} = _
    by_cases hw : w ∈ q.completeChordFootprint j
    · rw [indicator_of_mem hw]
      exact q.completeChord_fiber_volume hj hw
    · rw [indicator_of_notMem hw]
      suffices {t : ℝ | Fin.cons t w ∈ q.completeChordRegion j} = ∅ by simp [this]
      exact eq_empty_iff_forall_notMem.mpr fun t ht => hw ⟨t, ht⟩
  have h := congrArg ENNReal.toReal hvol
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
  change volume.real (q.completeChordRegion j) =
    1 / |q.heightRow 0 j| * volume.real (q.completeChordFootprint j) at h
  rw [h]
  field_simp [abs_ne_zero.mpr hj]

/-- Equation (J) for the physical transverse footprint, including tied normals. -/
theorem completeChord_projection_formula (q : UnitCube 3) :
    let j := q.dominantNormal 0
    volume.real (q.completeChordFootprint j) =
      |q.heightRow 0 j| *
        ∏ k : Fin 2, (1 - |q.heightRow 0 (j.succAbove k)| / |q.heightRow 0 j|) := by
  dsimp only
  rw [q.area_completeChordFootprint (q.dominantNormal_ne_zero 0)]
  exact congrArg (fun v : ℝ => |q.heightRow 0 (q.dominantNormal 0)| * v)
    q.volumeReal_completeChordRegion

/-- The volume missed by complete chords is linear in the transverse tilt. The
excess of their volume over their projection area is quadratic in the tilt. -/
theorem completeChord_costs (q : UnitCube 3) :
    let j := q.dominantNormal 0
    1 - volume.real (q.completeChordRegion j) ≤
        ∑ k : Fin 2, |q.heightRow 0 (j.succAbove k)| / |q.heightRow 0 j| ∧
      volume.real (q.completeChordRegion j) - volume.real (q.completeChordFootprint j) ≤
        ∑ k : Fin 2, q.heightRow 0 (j.succAbove k) ^ 2 := by
  let j := q.dominantNormal 0
  let a := |q.heightRow 0 j|
  let b (k : Fin 2) := |q.heightRow 0 (j.succAbove k)| / a
  have ha : 0 < a := abs_pos.mpr (q.dominantNormal_ne_zero 0)
  have ha₁ : a ≤ 1 := q.abs_heightRow_le_one 0 j
  have hb (k) : 0 ≤ b k ∧ b k ≤ 1 :=
    ⟨div_nonneg (abs_nonneg _) ha.le, (div_le_one ha).mpr (q.le_dominantNormal 0 _)⟩
  have hvol : volume.real (q.completeChordRegion j) = (1 - b 0) * (1 - b 1) := by
    simpa only [Fin.prod_univ_two, b, a, j] using q.volumeReal_completeChordRegion
  have hvol₁ : volume.real (q.completeChordRegion j) ≤ 1 := by
    rw [hvol]
    calc
      _ ≤ 1 * (1 - b 1) := mul_le_mul_of_nonneg_right (by linarith only [(hb 0).1])
        (by linarith only [(hb 1).2])
      _ ≤ 1 := by linarith only [(hb 1).1]
  have hs : a ^ 2 + (∑ k : Fin 2, q.heightRow 0 (j.succAbove k) ^ 2) = 1 := by
    simpa only [a, sq_abs, Fin.sum_univ_succAbove _ j] using q.sum_sq_heightRow 0
  change 1 - volume.real (q.completeChordRegion j) ≤ ∑ k, b k ∧ _
  constructor
  · rw [hvol, Fin.sum_univ_two]
    nlinarith only [mul_nonneg (hb 0).1 (hb 1).1]
  · change volume.real (q.completeChordRegion j) - volume.real (q.completeChordFootprint j) ≤ _
    rw [q.area_completeChordFootprint (q.dominantNormal_ne_zero 0)]
    change volume.real (q.completeChordRegion j) - a * volume.real (q.completeChordRegion j) ≤ _
    nlinarith only [hs, mul_nonneg (sub_nonneg.mpr ha₁) (sub_nonneg.mpr hvol₁),
      mul_nonneg ha.le (sub_nonneg.mpr ha₁)]

end SquarePacking.HypercubePacking.UnitCube
