module

public import SquarePacking.CubePacking.Asymptotics.FaceContact
public import SquarePacking.CubePacking.Sections.HorizontalSlices
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Heights and exposed affine gaps in transverse sections

A mixed height meets interiors of both labels. The exceptional heights swept by
a nearly horizontal face have length controlled by its slopes. On the other
heights an exposed affine gap charges the slope mismatch to uncovered area.
The estimates allow the exposed pair and the patch to vary with height. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.HypercubePacking.Junction

/-- A section in the given coordinate direction meets interiors of cubes with
both labels inside the test box. -/
def mixedHeights {ι : Type*} (q : ι → UnitCube 3) (label : ι → Bool)
    (D : Set (Point 3)) (j : Fin 3) : Set ℝ :=
  let occupied (b : Bool) := (Function.eval j) '' (D ∩ ⋃ i : {i // label i = b}, (q i.val).openTile)
  occupied false ∩ occupied true

theorem isOpen_mixedHeights {ι : Type*} (q : ι → UnitCube 3) (label : ι → Bool)
    {D : Set (Point 3)} (hD : IsOpen D) (j : Fin 3) : IsOpen (mixedHeights q label D j) := by
  have ho (b : Bool) := (isOpenMap_eval j) _
    (hD.inter (isOpen_iUnion fun i : {i // label i = b} => (q i.val).isOpen_openTile))
  exact (ho false).inter (ho true)

/-- The interval of heights swept by one active face over a transverse square
has length at most its width times the sum of the two absolute slopes. -/
theorem volume_swept_face_le (a : SignedAxis) (q : UnitCube 3) (p : Point 3) (h : ℝ)
    (r : ℝ) :
    volume (a.graph q p h '' Icc (-r,-r) (r,r)) ≤
      ENNReal.ofReal (2 * r * (|a.slope q 0| + |a.slope q 1|)) := by
  let d := r * (|a.slope q 0| + |a.slope q 1|)
  let c := a.offset q p h
  have H : a.graph q p h '' Icc (-r,-r) (r,r) ⊆ Icc (c - d) (c + d) := by
    rintro _ ⟨w, hw, rfl⟩
    have h₀ := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hw.1.1, hw.2.1⟩)
      (abs_nonneg (a.slope q 0))
    have h₁ := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hw.1.2, hw.2.2⟩)
      (abs_nonneg (a.slope q 1))
    have hsum := abs_add_le (a.slope q 0 * w.1) (a.slope q 1 * w.2)
    simp only [abs_mul] at hsum
    have hab := abs_le.mp (hsum.trans (add_le_add h₀ h₁))
    dsimp only [SignedAxis.graph, c, d]
    constructor <;> nlinarith only [hab.1, hab.2]
  apply (measure_mono H).trans_eq
  rw [Real.volume_Icc]
  congr 1
  dsimp only [d]
  ring

/-- Two facing straight edges on a horizontal section, in either transverse
coordinate direction. The patch is parametrized by `-r ≤ t ≤ r`. -/
structure AffineSectionGap where
  origin : ℝ × ℝ
  swap : Bool
  lowerOffset : ℝ
  lowerSlope : ℝ
  upperOffset : ℝ
  upperSlope : ℝ

namespace AffineSectionGap

def lower (g : AffineSectionGap) (x : ℝ) := g.lowerOffset + g.lowerSlope*x
def upper (g : AffineSectionGap) (x : ℝ) := g.upperOffset + g.upperSlope*x

def point (g : AffineSectionGap) (w : ℝ × ℝ) : ℝ × ℝ :=
  g.origin + if g.swap then Prod.swap w else w

/-- Throughout the patch the two graphs are ordered, and the open strip between
them lies in the uncovered part of the section. -/
def LiesIn (g : AffineSectionGap) (r : ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  (∀ x ∈ Icc (-r) r, g.lower x ≤ g.upper x) ∧
    ∀ x ∈ Icc (-r) r, ∀ y ∈ Ioo (g.lower x) (g.upper x), g.point (x, y) ∈ U

private theorem measurePreserving_point (g : AffineSectionGap) : MeasurePreserving g.point := by
  have hadd : MeasurePreserving (fun w : ℝ × ℝ => g.origin + w) volume volume :=
    (measurePreserving_add_left (volume : Measure ℝ) g.origin.1).prod
      (measurePreserving_add_left (volume : Measure ℝ) g.origin.2)
  have hswap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  cases he : g.swap
  · change MeasurePreserving (fun w => g.origin + if g.swap then Prod.swap w else w)
    simpa [he] using hadd
  · change MeasurePreserving (fun w => g.origin + if g.swap then Prod.swap w else w)
    simpa [he, Function.comp_def] using hadd.comp hswap

/-- An exposed slope mismatch on a segment of length `2r` costs at least
`2r²` times the mismatch in actual uncovered area. -/
theorem area_le (g : AffineSectionGap) {r : ℝ} (hr : 0 < r) {U : Set (ℝ × ℝ)}
    (hU : MeasurableSet U) (h : g.LiesIn r U) :
    ENNReal.ofReal (2*r^2*|g.upperSlope - g.lowerSlope|) ≤ volume U := by
  have he (x) : (g.upper - g.lower) x = (g.upperOffset - g.lowerOffset) +
      (g.upperSlope - g.lowerSlope)*x := by simp only [Pi.sub_apply, upper, lower]; ring
  have side : r*|g.upperSlope - g.lowerSlope| ≤ g.upperOffset - g.lowerOffset := by
    by_cases hs : 0 ≤ g.upperSlope - g.lowerSlope
    · have hh := sub_nonneg.mpr (h.1 (-r) ⟨le_rfl, by linarith⟩)
      rw [abs_of_nonneg hs]
      dsimp [upper,lower] at hh
      linarith
    · have hh := sub_nonneg.mpr (h.1 r ⟨by linarith, le_rfl⟩)
      rw [abs_of_neg (lt_of_not_ge hs)]
      dsimp [upper,lower] at hh
      linarith
  have hl : Continuous g.lower := by unfold lower; fun_prop
  have hu : Continuous g.upper := by unfold upper; fun_prop
  have harea := volume_regionBetween_eq_integral (μ := volume)
    (hl.continuousOn.integrableOn_compact isCompact_Icc)
    (hu.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc h.1
  have hinc : regionBetween g.lower g.upper (Icc (-r) r) ⊆ g.point ⁻¹' U :=
    fun _ hw => h.2 _ hw.1 _ hw.2
  have hle := measure_mono (μ := volume) hinc
  rw [g.measurePreserving_point.measure_preimage hU.nullMeasurableSet, Measure.volume_eq_prod,
    harea, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
    at hle
  simp_rw [he, integral_affine_symmetric] at hle
  apply (ENNReal.ofReal_le_ofReal _).trans hle
  nlinarith only [mul_le_mul_of_nonneg_left side hr.le]

end AffineSectionGap

/-- Heights admitting an uncovered strip between two affine graphs, over a
segment of length `2r` and with absolute slope difference at least `t`. -/
def exposedHeights (U : Set (Point 3)) (r t : ℝ) : Set ℝ :=
  {z | ∃ g : AffineSectionGap,
    g.LiesIn r (CubePacking.atHeight z ⁻¹' U) ∧ t ≤ |g.upperSlope - g.lowerSlope|}

/-- A missing quadrant containing an uncovered square of side `2r` supplies an
exposed strip at every slope threshold at most one. -/
theorem mem_exposedHeights_of_square {U : Set (Point 3)} {z r t : ℝ} (ht : t ≤ 1) (o : ℝ × ℝ)
    (h : ∀ x ∈ Icc (-r) r, ∀ y ∈ Icc (-r) r, CubePacking.atHeight z (o + (x, y)) ∈ U) :
    z ∈ exposedHeights U r t := by
  let g : AffineSectionGap := ⟨o, false, -r, 0, 0, 1⟩
  refine ⟨g, ⟨?_, ?_⟩, by simpa [g] using ht⟩
  · intro x hx
    simpa [g, AffineSectionGap.lower, AffineSectionGap.upper] using hx.1
  · intro x hx y hy
    have hy' : y ∈ Ioo (-r) x := by
      simpa [g, AffineSectionGap.lower, AffineSectionGap.upper] using hy
    exact h x hx y ⟨hy'.1.le, hy'.2.le.trans hx.2⟩

/-- The total uncovered volume bounds the outer measure of *all* exposed heights.
The facing edges, their location and the choice of transverse coordinate may vary
freely with height. -/
theorem volume_exposed_heights_le {U : Set (Point 3)} (hU : MeasurableSet U)
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ENNReal.ofReal (2 * r ^ 2 * t) * volume (exposedHeights U r t) ≤ volume U := by
  let sectionArea := fun z : ℝ => volume (CubePacking.atHeight z ⁻¹' U)
  have hc : Continuous (fun w : ℝ × (ℝ × ℝ) => CubePacking.atHeight w.1 w.2) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
    · exact continuous_fst
  have hm : Measurable sectionArea :=
    measurable_measure_prodMk_left (ν := (volume : Measure (ℝ × ℝ))) (hU.preimage hc.measurable)
  have hsub : exposedHeights U r t ⊆ {z | ENNReal.ofReal (2 * r ^ 2 * t) ≤ sectionArea z} := by
    rintro z ⟨g, hg, ht⟩
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht (by positivity))).trans
      (g.area_le hr (hU.preimage (CubePacking.continuous_atHeight z).measurable) hg)
  rw [CubePacking.volume_eq_lintegral_slice hU]
  exact (mul_le_mul_right (measure_mono hsub) _).trans (mul_meas_ge_le_lintegral hm _)

end SquarePacking.HypercubePacking.Junction
