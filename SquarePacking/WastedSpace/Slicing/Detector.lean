module

public import SquarePacking.WastedSpace.UniformWaste
public import SquarePacking.WastedSpace.GridThreshold.Weight
import SquarePacking.Geometry.EdgeContact
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The period-one detector for the fractional part

On each period its primitive is the distance to the nearest integer.
Completing the long intrinsic direction of each tile to a period costs
at most the secant excess. One completion suffices here.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.Slicing

open MeasureTheory Set Real
open scoped ENNReal

def wave (t : ℝ) := if Int.fract t < 1 / 2 then (1 : ℝ) else -1

private theorem periodic : Function.Periodic wave 1 :=
  fun x => by simp [wave,Int.fract_add_one]

private theorem simple : Measurable wave :=
  Measurable.ite (measurableSet_lt measurable_fract measurable_const)
    measurable_const measurable_const

private theorem unit (x) : ‖wave x‖ = 1 := by unfold wave; split <;> simp

private theorem intWave (a b) : IntervalIntegrable wave volume a b := by
  rw [intervalIntegrable_iff]
  exact IntegrableOn.of_bound measure_Ioc_lt_top simple.aestronglyMeasurable 1
    (ae_of_all _ fun t => (unit t).le)

private theorem half {a b v : ℝ} (h : a ≤ b) (hv : ∀ x ∈ Ico a b, wave x = v) :
    (∫ t in a..b, wave t) = (b - a) * v := by
  rw [intervalIntegral.integral_of_le h,← integral_Ico_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Ico hv,setIntegral_const,smul_eq_mul,
    measureReal_def,Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr h)]

theorem residual {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1) :
    (∫ t in 0..r, wave t) = min r (1 - r) := by
  have a (s) (hs : 0 ≤ s) (le : s ≤ 1 / 2) : (∫ t in 0..s, wave t) = s := by
    rw [half (v := 1) hs (by
      intro x hx
      have h := hx.2.trans_le le
      rw [wave,Int.fract_eq_self.mpr ⟨hx.1,by linarith⟩,ite_eq_left h])]
    ring
  rcases le_total r (1 / 2) with h|h
  · exact (a r lo h).trans (min_eq_left (by linarith)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (intWave 0 (1 / 2)) (intWave _ r),
    a _ (by norm_num) le_rfl,half (v := -1) h (by
      intro x hx
      rw [wave,Int.fract_eq_self.mpr ⟨by linarith [hx.1],hx.2.trans_le hi⟩,
        ite_eq_right hx.1.not_gt]),
    min_eq_right (by linarith)]
  ring

theorem primitive (L : ℝ) : (∫ t in 0..L, wave t) = integerDistance L := by
  let r := Int.fract L
  have h := periodic.intervalIntegral_add_zsmul_eq ⌊L⌋ r intWave
  have eq : r + ⌊L⌋ • (1 : ℝ) = L := by
    simp only [r,zsmul_eq_mul, mul_one, Int.fract, sub_add_cancel]
  rw [eq,periodic.intervalIntegral_add_eq r 0,zero_add,residual zero_le_one le_rfl] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (intWave 0 r) (intWave r L),h,
    residual (Int.fract_nonneg L) (Int.fract_lt_one L).le,integerDistance,
    abs_sub_round_eq_min]
  norm_num [r]

private abbrev I := Icc (-(1 / 2 : ℝ)) (1 / 2)

private theorem chord {x c : ℝ} (hc : 0 < c) (hi : c ≤ 1) :
    (∫ u in I, wave (x + c * u)) ≤ (1 - c) / c := by
  let a := x + c * (-(1 / 2))
  let b := x + c * (1 / 2)
  have full := intervalIntegral.integral_add_adjacent_intervals (intWave a b) (intWave b (a + 1))
  rw [periodic.intervalIntegral_add_eq a 0,zero_add,residual zero_le_one le_rfl] at full
  have comp : (∫ _ in b..a + 1, (-1 : ℝ)) ≤ ∫ t in b..a + 1, wave t := by
    apply intervalIntegral.integral_mono_on (by unfold a b; linarith)
      intervalIntegrable_const (intWave _ _)
    intro t _
    unfold wave
    split <;> norm_num
  rw [intervalIntegral.integral_const,smul_eq_mul] at comp
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_comp_add_mul wave hc.ne',smul_eq_mul,← div_eq_inv_mul,
    div_le_div_iff_of_pos_right hc]
  norm_num at full
  unfold a b at *
  linarith

private theorem normalized (q : UnitSquare) :
    (UnitSquare.mk q.center q.signedAngle).closedTile = q.closedTile := by
  obtain ⟨k,h⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp q.orientation_signedAngle
  have a : q.signedAngle = q.angle + k * (π / 2) := by
    change 4 * q.signedAngle - 4 * q.angle = _ at h
    linarith only [h,mul_comm (2 * π) (k : ℝ)]
  rw [a]
  exact q.closedTile_turn k

theorem tile (q : UnitSquare) :
    (∫ p in q.closedTile, wave p.1) ≤ 3 / 4 * q.inclination ^ 2 := by
  let Q := UnitSquare.mk q.center q.signedAngle
  let c := cos Q.angle
  let f (z : Point) := wave (Q.center.1 - sin Q.angle * z.2 + c * z.1)
  have mc : Measurable f := simple.comp (by fun_prop :
    Measurable (fun z : Point => Q.center.1 - sin Q.angle * z.2 + c * z.1))
  have hi : IntegrableOn f (I ×ˢ I) := IntegrableOn.of_bound
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top mc.aestronglyMeasurable 1
    (ae_of_all _ fun _ => (unit _).le)
  have frame := Q.measurePreserving_coord.setIntegral_preimage_emb
    (Q.continuous_coord.measurable.measurableEmbedding Q.coord_injective) f (I ×ˢ I)
  have eq (p) : f (Q.coord p) = wave p.1 := by
    apply congrArg wave
    have h := congrArg Prod.fst (Q.verticalLine_coord p)
    simp only [UnitSquare.verticalLine] at h
    unfold c
    linarith only [h]
  simp only [eq] at frame
  have hc : c = cos q.inclination := by
    change cos q.signedAngle = _
    rw [← q.abs_signedAngle,cos_abs]
  have cmin : 2 / 3 ≤ c := by
    have a := cos_le_cos_of_nonneg_of_le_pi q.inclination_nonneg
      (by linarith [pi_pos]) q.inclination_le
    rw [cos_pi_div_four] at a
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),sqrt_nonneg 2]
  have pos : 0 < c := by linarith
  have bound : (1 - c) / c ≤ 3 / 4 * q.inclination ^ 2 := by
    rw [div_le_iff₀ pos]
    nlinarith [one_sub_sq_div_two_le_cos (x := q.inclination),
      mul_le_mul_of_nonneg_left cmin (sq_nonneg q.inclination)]
  rw [← normalized q]
  change (∫ p in Q.coord ⁻¹' (I ×ˢ I), wave p.1) ≤ _
  rw [frame, Measure.volume_eq_prod,← Measure.prod_restrict]
  rw [IntegrableOn, Measure.volume_eq_prod,← Measure.prod_restrict] at hi
  rw [integral_prod_symm f hi]
  have one : volume.real I = 1 := by rw [volume_real_Icc_of_le (by norm_num)]; norm_num
  calc
    _ ≤ ∫ _ in I, 3 / 4 * q.inclination ^ 2 :=
      integral_mono hi.integral_prod_right (integrableOn_const measure_Icc_lt_top.ne)
        (fun y => (chord (x := Q.center.1 - sin Q.angle * y) pos (cos_le_one _)).trans bound)
    _ = _ := by simp [one]

theorem board {n : ℕ} {L : ℝ} (hl : 0 ≤ L) (P : Packing (Fin n) L L) :
    L * integerDistance L ≤ P.waste + 3 / 4 * P.angularEnergy := by
  let f := fun p : Point => wave p.1
  have hi : IntegrableOn f (rect L L) := IntegrableOn.of_bound
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top
    (simple.comp measurable_fst).aestronglyMeasurable 1 (ae_of_all _ fun _ => (unit _).le)
  have main : (∫ z in rect L L, f z) = L * integerDistance L := by
    rw [show f = (fun z : Point => wave z.1 * 1) by ext; simp [f],rect]
    simp only [Measure.volume_eq_prod]
    rw [setIntegral_prod_mul wave (fun _ : ℝ => (1 : ℝ)),integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hl,primitive,setIntegral_const,
      volume_real_Icc_of_le hl,sub_zero,smul_eq_mul,mul_one,mul_comm]
  have mass := integral_uncovered_eq_sub_tiles P hi
  rw [main] at mass
  have gap : (∫ p in P.uncovered, f p) ≤ P.waste := by
    have w : volume P.uncovered ≠ ⊤ := by rw [P.volume_uncovered hl]; finiteness
    calc
      _ ≤ ∫ _ in P.uncovered, (1 : ℝ) := integral_mono (hi.mono_set sdiff_subset)
        (integrableOn_const w) (fun p => (le_abs_self _).trans (by
          rw [← Real.norm_eq_abs]; exact (unit _).le))
      _ = _ := by rw [setIntegral_const,measureReal_def,P.volume_uncovered hl,
          ENNReal.toReal_ofReal (P.waste_nonneg hl hl),smul_eq_mul,mul_one]
  have sum : (∑ i, ∫ p in (P.tile i).closedTile, f p) ≤ 3 / 4 * P.angularEnergy := by
    rw [Packing.angularEnergy,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => tile _
  linarith only [mass,gap,sum]

end SquarePacking.WastedSpace.Slicing
