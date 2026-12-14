module

public import SquarePacking.Geometry.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # The hole and overlap of a nearly aligned unit square

In coordinates relative to the centre phase, the neighbouring lattice copies
have centres at half-integers. Section 1 of *One more square above a grid*
matches the retained corner of the central hole to a retained part of the
overlap above it. In board coordinates the matching is a reflection on each
vertical line, which preserves Lebesgue measure by Fubini.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.WastedSpace.GridTile

/-- No half-integer-centred lattice copy meets the open square hole in
intrinsic coordinates. If it did, both rotated components of its centre
would have absolute value less than `(cos θ + sin θ)/2`. The centre would
lie in the open unit disk, leaving just four candidates. -/
theorem hole_disjoint_lattice_tile (θ : ℝ) (i j : ℤ) :
    let a := (Real.cos θ + Real.sin θ - 1) / 2
    Disjoint ((UnitSquare.mk 0 θ).coord ⁻¹' (Ioo (-a) a ×ˢ Ioo (-a) a))
      (UnitSquare.mk ((i : ℝ) + 1 / 2, (j : ℝ) + 1 / 2) θ).closedTile := by
  intro a
  rw [Set.disjoint_left]
  intro p hp hq
  let c := Real.cos θ
  let s := Real.sin θ
  let u := (i : ℝ) + 1 / 2
  let v := (j : ℝ) + 1 / 2
  let r := u * c + v * s
  let t := -u * s + v * c
  let b := (c + s) / 2
  have hunit : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hpr : |r| < b ∧ |t| < b := by
    rcases hp with ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    rcases hq with ⟨⟨h₅, h₆⟩, h₇, h₈⟩
    dsimp [UnitSquare.coord] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    dsimp [a] at h₁ h₂ h₃ h₄
    dsimp [r, t, u, v, b, c, s]
    rw [abs_lt, abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, by constructor <;> linarith⟩
  have hrad : u ^ 2 + v ^ 2 < 1 := calc
    _ = r ^ 2 + t ^ 2 := by dsimp [r, t]; linear_combination -(u ^ 2 + v ^ 2) * hunit
    _ < b ^ 2 + b ^ 2 := by
      have hb := (abs_nonneg r).trans hpr.1.le
      have h₁ := (sq_lt_sq₀ (abs_nonneg r) hb).mpr hpr.1
      have h₂ := (sq_lt_sq₀ (abs_nonneg t) hb).mpr hpr.2
      simpa only [sq_abs] using add_lt_add h₁ h₂
    _ ≤ 1 := by dsimp [b]; nlinarith [sq_nonneg (c - s)]
  have hindex (l : ℤ) (hl : ((l : ℝ) + 1 / 2) ^ 2 < 1) : l = -1 ∨ l = 0 := by
    have hlow : (-2 : ℝ) < l := by nlinarith
    have hhigh : (l : ℝ) < 1 := by nlinarith
    have lo : -2 < l := by exact_mod_cast hlow
    have hi : l < 1 := by exact_mod_cast hhigh
    omega
  have hi := hindex i (by change u ^ 2 < 1; linarith [sq_nonneg v])
  have hj := hindex j (by change v ^ 2 < 1; linarith [sq_nonneg u])
  rw [abs_lt, abs_lt] at hpr
  dsimp [r, t, u, v, b] at hpr
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> push_cast at hpr <;>
    linarith [hpr.1.1, hpr.1.2, hpr.2.1, hpr.2.2]

/-- The intrinsic coordinate rectangle occupied by both neighbouring copies. -/
theorem overlap_eq (θ : ℝ) (hc : 0 ≤ Real.cos θ) (hs : 0 ≤ Real.sin θ) :
    let c := Real.cos θ
    let s := Real.sin θ
    let a := (c + s - 1) / 2
    let b := (1 - c + s) / 2
    (UnitSquare.mk (1 / 2, 1 / 2) θ).closedTile ∩
      (UnitSquare.mk (-(1 / 2), 1 / 2) θ).closedTile =
      (UnitSquare.mk 0 θ).coord ⁻¹' (Icc a b ×ˢ Icc a (1 - b)) := by
  dsimp only
  ext p
  simp only [mem_inter_iff, UnitSquare.closedTile, mem_preimage, mem_prod, mem_Icc,
    UnitSquare.coord, Prod.fst_zero, Prod.snd_zero, sub_zero]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨⟨by linarith [h₁.1], by linarith [h₃.2]⟩, by linarith [h₄.1], by linarith [h₂.2]⟩
  · rintro ⟨⟨hr, hr'⟩, ht, ht'⟩
    exact ⟨⟨⟨by linarith, by linarith⟩, by constructor <;> linarith⟩,
      ⟨by linarith, by linarith⟩, by constructor <;> linarith⟩

/-- Each overlap has half the area of the square hole of side `2a`. -/
theorem volume_overlap (θ : ℝ) (hc : 0 ≤ Real.cos θ) (hs : 0 ≤ Real.sin θ) :
    volume.real ((UnitSquare.mk (1 / 2, 1 / 2) θ).closedTile ∩
      (UnitSquare.mk (-(1 / 2), 1 / 2) θ).closedTile) =
      2 * ((Real.cos θ + Real.sin θ - 1) / 2) ^ 2 := by
  rw [overlap_eq θ hc hs, measureReal_def,
    (UnitSquare.mk 0 θ).measurePreserving_coord.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith [Real.cos_le_one θ]),
    ENNReal.toReal_ofReal (by linarith [Real.sin_le_one θ])]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Reflection in intrinsic coordinates about the corner `(a,a)`, written
in board coordinates. Each vertical fibre is reflected about one height. -/
def cornerReflection (a c s : ℝ) (p : Point) : Point :=
  (p.1, (a * (c + s) - (c ^ 2 - s ^ 2) * p.1) / (s * c) - p.2)

theorem measurePreserving_cornerReflection (a c s : ℝ) :
    MeasurePreserving (cornerReflection a c s) volume volume := by
  apply (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun u v : ℝ => (a * (c + s) - (c ^ 2 - s ^ 2) * u) / (s * c) - v)
  · unfold Function.uncurry
    fun_prop
  · exact Filter.Eventually.of_forall fun _ =>
      ((volume : Measure ℝ).measurePreserving_sub_left _).map_eq

private theorem reflected_coordinates {a c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (p : Point) :
    let r := c * p.1 + s * p.2
    let t := -s * p.1 + c * p.2
    let q := cornerReflection a c s p
    c * q.1 + s * q.2 = a + (s / c) * (a - t) ∧
    -s * q.1 + c * q.2 = a + (c / s) * (a - r) ∧
    q.2 - p.2 = (a - r) / s + (a - t) / c := by
  dsimp [cornerReflection]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hs.ne', hc.ne'] <;> ring

/-- Area comparison in the positive quadrant of the lifted hole. The lower
retention edges in both coordinates are at least `L`. The three bounds on
`d = 2(a-cL)` keep the reflected point inside the overlap and below the next
horizontal slit. The other three quadrants follow by quarter-turns. -/
theorem retained_corner_le_overlap {a b c s L x₀ x₁ y₀ y₁ : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hsc : s ≤ c) (hunit : c ^ 2 + s ^ 2 = 1)
    (hx : L ≤ x₀) (hy : L ≤ y₀)
    (hr : s / c * (2 * (a - c * L)) ≤ b - a)
    (ht : c / s * (2 * (a - c * L)) ≤ 1 - b - a)
    (hv : a * (s + c) + (2 * (a - c * L)) / s + (2 * (a - c * L)) / c ≤ y₁) :
    let intrinsic := fun p : Point => (c * p.1 + s * p.2, -s * p.1 + c * p.2)
    let retained := Icc x₀ x₁ ×ˢ Icc y₀ y₁
    volume (retained ∩ intrinsic ⁻¹' (Icc (-a) a ×ˢ Icc (-a) a)) ≤
      volume (retained ∩ intrinsic ⁻¹' (Icc a b ×ˢ Icc a (1 - b))) := by
  intro intrinsic retained
  let T := retained ∩ intrinsic ⁻¹' (Icc a b ×ˢ Icc a (1 - b))
  have hT : MeasurableSet T := (measurableSet_Icc.prod measurableSet_Icc).inter
    ((measurableSet_Icc.prod measurableSet_Icc).preimage (by dsimp [intrinsic]; fun_prop))
  rw [← (measurePreserving_cornerReflection a c s).measure_preimage hT.nullMeasurableSet]
  apply measure_mono
  rintro p ⟨⟨hpx, hpy⟩, ⟨_, hpr⟩, _, hpt⟩
  let r := c * p.1 + s * p.2
  let t := -s * p.1 + c * p.2
  change r ≤ a at hpr
  change t ≤ a at hpt
  have hd : (a - r) + (a - t) ≤ 2 * (a - c * L) := by
    dsimp [r, t]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hsc) (sub_nonneg.mpr (hx.trans hpx.1)),
      mul_nonneg (add_nonneg hc.le hs.le) (sub_nonneg.mpr (hy.trans hpy.1))]
  have hξ : a - r ≤ 2 * (a - c * L) := by linarith
  have hζ : a - t ≤ 2 * (a - c * L) := by linarith
  let q := cornerReflection a c s p
  obtain ⟨hqr, hqt, hqv⟩ := reflected_coordinates (a := a) hc hs p
  change c * q.1 + s * q.2 = a + s / c * (a - t) at hqr
  change -s * q.1 + c * q.2 = a + c / s * (a - r) at hqt
  change q.2 - p.2 = (a - r) / s + (a - t) / c at hqv
  have hpheight : p.2 ≤ a * (s + c) := calc
    _ = s * r + c * t := by dsimp [r, t]; linear_combination -p.2 * hunit
    _ ≤ s * a + c * a := add_le_add (mul_le_mul_of_nonneg_left hpr hs.le)
      (mul_le_mul_of_nonneg_left hpt hc.le)
    _ = _ := by ring
  change q ∈ T
  refine ⟨⟨hpx, ?_, ?_⟩, ?_, ?_⟩
  · linarith [hpy.1, div_nonneg (sub_nonneg.mpr hpr) hs.le, div_nonneg (sub_nonneg.mpr hpt) hc.le]
  · linarith [div_le_div_of_nonneg_right hξ hs.le, div_le_div_of_nonneg_right hζ hc.le]
  · change a ≤ c * q.1 + s * q.2 ∧ c * q.1 + s * q.2 ≤ b
    rw [hqr]
    exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hpt)),
      by linarith [(mul_le_mul_of_nonneg_left hζ (div_nonneg hs.le hc.le)).trans hr]⟩
  · change a ≤ -s * q.1 + c * q.2 ∧ -s * q.1 + c * q.2 ≤ 1 - b
    rw [hqt]
    exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hpr)),
      by linarith [(mul_le_mul_of_nonneg_left hξ (div_nonneg hc.le hs.le)).trans ht]⟩

end SquarePacking.WastedSpace.GridTile
