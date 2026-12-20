module

public import SquarePacking.Geometry.SignedSlope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import AboveInt.SignedTileBound
import SquarePacking.Geometry.EdgeContact
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The unmasked axial test

An intrinsic slice of a rotated unit tile sees a coordinate interval of length
`cos θ`. Complete it to a full period. The missing arc has length `1 - cos θ`
and stays near the grid phase of the tile centre. This gives the lower bound
used in the last energy estimate of *One more square above a grid*.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.WastedSpace.GridTile

private abbrev I : Set ℝ := Icc (-(1 / 2)) (1 / 2)

private theorem slice_lower {p : ℝ → ℝ} (hp : Continuous p) (per : Function.Periodic p 1)
    {c x v B : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (gap : ∀ t ∈ Icc (x + v + c / 2) (x + v + 1 - c / 2), p t ≤ B) :
    ((∫ t in (0 : ℝ)..1, p t) - (1 - c) * B) / c ≤ ∫ r in I, p (x + v + c * r) := by
  let l := x + v + c * (-(1 / 2))
  let u := x + v + c * (1 / 2)
  have hlen : l + 1 - u = 1 - c := by dsimp [l, u]; ring
  have hgap : (∫ t in u..(l + 1), p t) ≤ (1 - c) * B := by
    rw [← hlen, ← smul_eq_mul, ← intervalIntegral.integral_const]
    apply intervalIntegral.integral_mono_on (by dsimp [u, l]; linarith)
      (hp.intervalIntegrable ..) intervalIntegrable_const
    intro t ht
    exact gap _ ⟨by linarith only [ht.1, show u = x + v + c / 2 by dsimp [u]; ring],
      by linarith only [ht.2, show l + 1 = x + v + 1 - c / 2 by dsimp [l]; ring]⟩
  have hfull := intervalIntegral.integral_add_adjacent_intervals
    (hp.intervalIntegrable (μ := volume) l u) (hp.intervalIntegrable u (l + 1))
  rw [per.intervalIntegral_add_eq l 0, zero_add] at hfull
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_comp_add_mul p hc.ne', smul_eq_mul, ← div_eq_inv_mul]
  apply (div_le_div_iff_of_pos_right hc).mpr
  linarith only [hgap, hfull]

/-- A bound for one axial contribution averaged over all transverse slices. -/
private theorem average_lower {p : ℝ → ℝ} (hp : Continuous p) (per : Function.Periodic p 1)
    {c s x B : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (gap : ∀ t, |t - (x + 1 / 2)| ≤ (1 - c + |s|) / 2 → p t ≤ B) :
    ((∫ t in (0 : ℝ)..1, p t) - (1 - c) * B) / c ≤
      ∫ t in I, ∫ r in I, p (x + s * t + c * r) := by
  let F := fun z : Point => p (x + s * z.1 + c * z.2)
  have hf : Continuous F := by dsimp [F]; fun_prop
  have hi := hf.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc :
    IsCompact (I ×ˢ I))
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  have len : volume.real I = 1 := by rw [Real.volume_real_Icc_of_le (by norm_num)]; norm_num
  calc
    _ = ∫ _ in I, ((∫ t in (0 : ℝ)..1, p t) - (1 - c) * B) / c := by simp [len]
    _ ≤ _ := by
      apply setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
        hi.integral_prod_left measurableSet_Icc
      intro t ht
      apply slice_lower (x := x) (v := s * t) (B := B) hp per hc hc₁
      intro y hy
      apply gap
      have habs : |s * t| ≤ |s| * (1 / 2) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ht) (abs_nonneg _)
      rw [abs_le] at habs ⊢
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- The discrepancy of the axial test on an actual tile. If the missing arcs
in the two coordinates have weight at most `Bx` and `By`, the lower bound
depends only on their sum and the period mean. -/
theorem axial_mass_lower (q : UnitSquare) {p : ℝ → ℝ} (hp : Continuous p)
    (per : Function.Periodic p 1) (hc : 0 < Real.cos q.angle) (Bx By : ℝ)
    (gapX : ∀ t, |t - (q.center.1 + 1 / 2)| ≤
      (1 - Real.cos q.angle + |Real.sin q.angle|) / 2 → p t ≤ Bx)
    (gapY : ∀ t, |t - (q.center.2 + 1 / 2)| ≤
      (1 - Real.cos q.angle + |Real.sin q.angle|) / 2 → p t ≤ By) :
    let μ := ∫ t in (0 : ℝ)..1, p t
    (2 * μ - (Bx + By)) * (1 / Real.cos q.angle - 1) ≤
      (∫ z in q.closedTile, p z.1 + p z.2) - 2 * μ := by
  intro μ
  let c := Real.cos q.angle
  let s := Real.sin q.angle
  let f := fun z : Point => p (q.center.1 + (-s) * z.2 + c * z.1)
  let g := fun z : Point => p (q.center.2 + s * z.1 + c * z.2)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hfI := hf.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc :
    IsCompact (I ×ˢ I))
  have hgI := hg.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc :
    IsCompact (I ×ˢ I))
  have hframe := q.measurePreserving_coord.setIntegral_preimage_emb
    (q.continuous_coord.measurable.measurableEmbedding q.coord_injective)
    (fun z => f z + g z) (I ×ˢ I)
  have heq (z : Point) : f (q.coord z) + g (q.coord z) = p z.1 + p z.2 := by
    have hx := congrArg Prod.fst (q.verticalLine_coord z)
    have hy := congrArg Prod.snd (q.verticalLine_coord z)
    dsimp [UnitSquare.verticalLine] at hx hy
    congr 1 <;> apply congrArg p
    · dsimp [c, s]; linarith only [hx]
    · dsimp [c, s]; linarith only [hy]
  simp only [heq] at hframe
  rw [UnitSquare.closedTile, hframe, integral_add hfI hgI]
  unfold IntegrableOn at hfI hgI
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hfI hgI ⊢
  rw [integral_prod_symm f hfI, integral_prod g hgI]
  have hX := average_lower (c := c) (s := -s) hp per hc (Real.cos_le_one ..)
    (by simpa only [abs_neg] using gapX)
  have hY := average_lower (c := c) (s := s) hp per hc (Real.cos_le_one ..) gapY
  have hb := add_le_add hX hY
  change (μ - (1 - c) * Bx) / c + (μ - (1 - c) * By) / c ≤ _ at hb
  dsimp only [f, g, c, s] at hb ⊢
  linarith only [hb, show (μ - (1 - Real.cos q.angle) * Bx) / Real.cos q.angle +
    (μ - (1 - Real.cos q.angle) * By) / Real.cos q.angle =
    (2 * μ - (Bx + By)) * (1 / Real.cos q.angle - 1) + 2 * μ by field_simp; ring]

private theorem signedAngle_closedTile (q : UnitSquare) :
    (UnitSquare.mk q.center q.signedAngle).closedTile = q.closedTile := by
  obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp q.orientation_signedAngle
  have hangle : q.signedAngle = q.angle + (j : ℝ) * (Real.pi / 2) := by
    change 4 * q.signedAngle - 4 * q.angle = _ at hj
    linarith only [hj, mul_comm (2 * Real.pi) (j : ℝ)]
  rw [hangle]
  exact q.closedTile_turn j

/-- Uniform absolute error of the unmasked axial weight at any centre
and any inclination. -/
theorem abs_axial_mass_sub_mean (q : UnitSquare) {p : ℝ → ℝ} (hp : Continuous p)
    (per : Function.Periodic p 1) (h₀ : ∀ t, 0 ≤ p t) (h₁ : ∀ t, p t ≤ 1) :
    |(∫ z in q.closedTile, p z.1 + p z.2) - 2 * ∫ t in (0 : ℝ)..1, p t| ≤
      2 * q.inclination ^ 2 := by
  let Q := UnitSquare.mk q.center q.signedAngle
  let μ := ∫ t in (0 : ℝ)..1, p t
  have hμ : 0 ≤ μ := intervalIntegral.integral_nonneg zero_le_one (fun t _ => h₀ t)
  have hμ' : μ ≤ 1 := by
    have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (hp.intervalIntegrable ..) intervalIntegrable_const (fun t _ => h₁ t)
    simpa [μ] using h
  have hcos : Real.cos Q.angle = Real.cos q.inclination := by
    change Real.cos q.signedAngle = _
    rw [← q.abs_signedAngle, Real.cos_abs]
  have hc : 0 < Real.cos Q.angle := by
    rw [hcos]
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [q.inclination_nonneg, q.inclination_le, Real.pi_pos]
  let d := 1 / Real.cos Q.angle - 1
  have hd : 0 ≤ d := sub_nonneg.mpr ((one_le_div hc).mpr (Real.cos_le_one _))
  have hd' : d ≤ q.inclination ^ 2 := by
    dsimp only [d]
    rw [hcos]
    exact AboveInt.inv_cos_sub_one_le_sq q.inclination_nonneg q.inclination_le
  have hl := axial_mass_lower Q hp per hc 1 1 (fun t _ => h₁ t) (fun t _ => h₁ t)
  have hu := axial_mass_lower Q hp.neg (fun t => congrArg Neg.neg (per t)) hc 0 0
    (fun t _ => neg_nonpos.mpr (h₀ t)) (fun t _ => neg_nonpos.mpr (h₀ t))
  simp only [Pi.neg_apply, ← neg_add, integral_neg, intervalIntegral.integral_neg] at hu
  rw [← signedAngle_closedTile q, abs_le]
  change (2 * μ - (1 + 1)) * d ≤ _ at hl
  change (2 * -μ - (0 + 0)) * d ≤ _ at hu
  change -(2 * q.inclination ^ 2) ≤ (∫ z in Q.closedTile, p z.1 + p z.2) - 2 * μ ∧ _
  constructor
  · nlinarith only [hl, hd', mul_nonneg hμ hd]
  · nlinarith only [hu, hd', mul_nonneg (sub_nonneg.mpr hμ') hd]

/-- The secant excess dominates half the squared angle. The inequality
sin² θ ≥ θ² - θ⁴/3 is enough on this range. -/
theorem sq_div_two_le_secant_sub_one {θ : ℝ} (ht : |θ| ≤ 1) :
    θ ^ 2 / 2 ≤ 1 / Real.cos θ - 1 := by
  have cp : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_le.mp ht).1,Real.pi_gt_three],
      by linarith [(abs_le.mp ht).2,Real.pi_gt_three]⟩
  have small : θ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg θ) ht 2
  have sin2 : θ ^ 2 - θ ^ 4 / 3 ≤ Real.sin θ ^ 2 := by
    have e := Real.abs_sub_sin_le θ
    have v := mul_le_mul_of_nonneg_left e (abs_nonneg θ)
    have a4 : |θ| ^ 4 = θ ^ 4 := by
      rw [show |θ| ^ 4 = (|θ| ^ 2) ^ 2 by ring, sq_abs]; ring
    rw [← abs_mul, ← mul_div_assoc, ← pow_succ', a4] at v
    linarith only [(le_abs_self _).trans v,sq_nonneg (θ - Real.sin θ)]
  have aux : 2 * θ ^ 2 ≤ (2 + θ ^ 2) * Real.sin θ ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left sin2 (by positivity : 0 ≤ 2 + θ ^ 2),
      mul_le_mul_of_nonneg_left small (show 0 ≤ θ ^ 4 by positivity)]
  rw [div_sub_one cp.ne',le_div_iff₀ cp]
  have e : Real.sin θ ^ 2 ≤ 2 * (1 - Real.cos θ) := by
    linarith [Real.sin_sq_add_cos_sq θ,sq_nonneg (1 - Real.cos θ)]
  linarith only [aux,e,mul_le_mul_of_nonneg_left e (sq_nonneg θ)]

theorem sq_div_four_le_secant_sub_one {θ : ℝ} (ht : |θ| ≤ 1) :
    θ ^ 2 / 4 ≤ 1 / Real.cos θ - 1 := by
  linarith [sq_div_two_le_secant_sub_one ht,sq_nonneg θ]

/-- The positive axial contribution from Section 1. This uses the actual
inclination modulo a quarter-turn. Either coordinate of the centre suffices. -/
theorem axial_secant_near_grid_line (q : UnitSquare) {p : ℝ → ℝ} (hp : Continuous p)
    (per : Function.Periodic p 1) (hp₁ : ∀ t, p t ≤ 1)
    (zeroNear : ∀ (j : ℤ) (t : ℝ), |t - j| ≤ 3 / 25 → p t = 0)
    (hmean : 3 / 5 ≤ ∫ t in (0 : ℝ)..1, p t) (hθ : q.inclination ≤ 1 / 100)
    (near : (∃ j : ℤ, |q.center.1 - 1 / 2 - j| ≤ 1 / 10) ∨
      (∃ j : ℤ, |q.center.2 - 1 / 2 - j| ≤ 1 / 10)) :
    (1 / Real.cos q.inclination - 1) / 5 ≤
      (∫ z in q.closedTile, p z.1 + p z.2) - 2 * ∫ t in (0 : ℝ)..1, p t := by
  let θ := q.signedAngle
  let Q := UnitSquare.mk q.center θ
  have ht : |θ| ≤ 1 / 100 := q.abs_signedAngle.trans_le hθ
  have htsq : θ ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr ht
  have hc := Real.one_sub_sq_div_two_le_cos (x := θ)
  have hpos : 0 < Real.cos θ := by linarith
  let width := (1 - Real.cos θ + |Real.sin θ|) / 2
  have hw : width ≤ 1 / 50 := by dsimp [width]; linarith [Real.abs_sin_le_abs (x := θ)]
  have hz (x : ℝ) (j : ℤ) (hx : |x - 1 / 2 - j| ≤ 1 / 10) (t : ℝ)
      (htx : |t - (x + 1 / 2)| ≤ width) : p t ≤ 0 := by
    apply le_of_eq (zeroNear (j + 1) t ?_)
    push_cast
    rw [show t - (j + 1) = (t - (x + 1 / 2)) + (x - 1 / 2 - j) by ring]
    linarith [abs_add_le (t - (x + 1 / 2)) (x - 1 / 2 - j)]
  let μ := ∫ t in (0 : ℝ)..1, p t
  have hm : (2 * μ - 1) * (1 / Real.cos θ - 1) ≤
      (∫ z in q.closedTile, p z.1 + p z.2) - 2 * μ := by
    rw [← signedAngle_closedTile q]
    rcases near with ⟨j, hj⟩ | ⟨j, hj⟩
    · simpa only [zero_add] using axial_mass_lower Q hp per hpos 0 1
        (hz _ j hj) (fun t _ => hp₁ t)
    · simpa only [add_zero] using axial_mass_lower Q hp per hpos 1 0
        (fun t _ => hp₁ t) (hz _ j hj)
  apply le_trans _ hm
  rw [← q.abs_signedAngle, Real.cos_abs]
  have hscale := sq_div_two_le_secant_sub_one (ht.trans (by norm_num))
  have hμ : (1 / 5 : ℝ) ≤ 2 * μ - 1 := by dsimp [μ]; linarith only [hmean]
  change (1 / Real.cos θ - 1) / 5 ≤ _
  linarith only [mul_le_mul_of_nonneg_right hμ
    (by linarith [sq_nonneg θ] : 0 ≤ 1 / Real.cos θ - 1)]

theorem axial_mass_near_grid_line (q : UnitSquare) {p : ℝ → ℝ} (hp : Continuous p)
    (per : Function.Periodic p 1) (hp₁ : ∀ t, p t ≤ 1)
    (zeroNear : ∀ (j : ℤ) (t : ℝ), |t - j| ≤ 3 / 25 → p t = 0)
    (hmean : 3 / 5 ≤ ∫ t in (0 : ℝ)..1, p t) (hθ : q.inclination ≤ 1 / 100)
    (near : (∃ j : ℤ, |q.center.1 - 1 / 2 - j| ≤ 1 / 10) ∨
      (∃ j : ℤ, |q.center.2 - 1 / 2 - j| ≤ 1 / 10)) :
    q.inclination ^ 2 / 20 ≤
      (∫ z in q.closedTile, p z.1 + p z.2) - 2 * ∫ t in (0 : ℝ)..1, p t := by
  have small : |q.inclination| ≤ 1 := by
    rw [abs_of_nonneg q.inclination_nonneg]; linarith
  linarith only [axial_secant_near_grid_line q hp per hp₁ zeroNear hmean hθ near,
    sq_div_four_le_secant_sub_one small]

end SquarePacking.WastedSpace.GridTile
