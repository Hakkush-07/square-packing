module

public import AboveInt.CoarseAboveInteger
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single signed test for the union of two families of slits -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

variable {r : ℝ}

def signal (r x : ℝ) : ℝ := 1 - retainedWeight r x

def slitTest (r : ℝ) (a b : ℝ → ℝ) (z : Point) : ℝ :=
  1 - (1 - a z.2 * signal r z.1) * (1 - b z.1 * signal r z.2)

def active (r : ℝ) (a b : ℝ → ℝ) : Set Point :=
  {z | (0 < a z.2 ∧ Int.fract z.1 < r) ∨ (0 < b z.1 ∧ Int.fract z.2 < r)}

theorem active_subset (r : ℝ) (a b : ℝ → ℝ) : active r a b ⊆ AboveInt.slitSet r :=
  fun _ h => h.imp And.right And.right

theorem measurable_weight (r : ℝ) : Measurable (retainedWeight r) :=
  Measurable.ite (measurableSet_le measurable_const measurable_fract)
    measurable_const measurable_const

theorem weight_range (hu : r ≤ 1 / 2) (x : ℝ) :
    retainedWeight r x ∈ Icc (0 : ℝ) 2 := by
  have den : 0 < 1 - r := by linarith
  unfold retainedWeight
  split
  · exact ⟨by positivity, (inv_le_iff_one_le_mul₀ den).mpr (by linarith)⟩
  · exact ⟨le_rfl, by norm_num⟩

theorem signal_abs (hu : r ≤ 1 / 2) (x : ℝ) : |signal r x| ≤ 1 := by
  obtain ⟨l,u⟩ := weight_range hu x
  unfold signal
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The two masks can vary independently. Even where both slits are
active a hole contributes at most one unit per unit area. -/
theorem test_le_union {a b : ℝ → ℝ} (ha : ∀ x, a x ∈ Icc (0 : ℝ) 1)
    (hb : ∀ x, b x ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r) (hu : r ≤ 1 / 2) (z : Point) :
    slitTest r a b z ≤ (active r a b).indicator (fun _ => (1 : ℝ)) z := by
  have nn {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) (x : ℝ) : 0 ≤ 1 - t * signal r x :=
    sub_nonneg.mpr ((mul_le_of_le_one_right h.1
      (le_trans (le_abs_self _) (signal_abs hu x))).trans h.2)
  have one {t x : ℝ} (h : t ∈ Icc (0 : ℝ) 1) (miss : ¬ (0 < t ∧ Int.fract x < r)) :
      1 ≤ 1 - t * signal r x := by
    rcases h.1.eq_or_lt with eq | pos
    · simp [← eq]
    have h₁ : r ≤ Int.fract x := le_of_not_gt fun hx => miss ⟨pos,hx⟩
    have h₂ : 1 ≤ (1 - r)⁻¹ := (one_le_inv₀ (by linarith : 0 < 1 - r)).mpr (by linarith)
    simp only [signal, retainedWeight, ite_eq_left h₁]
    linarith only [mul_nonpos_of_nonneg_of_nonpos h.1 (sub_nonpos.mpr h₂)]
  unfold slitTest
  by_cases hz : z ∈ active r a b
  · rw [indicator_of_mem hz]
    exact sub_le_self _ (mul_nonneg (nn (ha _) _) (nn (hb _) _))
  rw [indicator_of_notMem hz]
  obtain ⟨x,y⟩ := not_or.mp hz
  exact sub_nonpos.mpr (one_le_mul_of_one_le_of_one_le (one (ha _) x) (one (hb _) y))

private theorem weight_mean (hr : 0 ≤ r) (hu : r ≤ 1 / 2) (y : ℝ) :
    ∫ t in Icc (0 : ℝ) 1, retainedWeight r (y + t) = 1 := by
  have per : Function.Periodic (retainedWeight r) 1 :=
    fun t => by simp [retainedWeight, Int.fract_add_one]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_left, add_zero, per.intervalIntegral_add_eq y 0, zero_add]
  exact integral_retainedWeight_one hr (by linarith)

/-- Average Daniel's joint estimate over one period of translations of the
tile. The unused coordinate has mean one, so either marginal inherits the
same estimate. -/
private theorem translated_average (hr : 0 ≤ r) (hu : r ≤ 1 / 2)
    (q : UnitSquare) (v : ℝ → Point) (hv : Continuous v) :
    1 - (∫ z in q.closedTile, ∫ t in Icc (0 : ℝ) 1, extraSquareTest r (z + v t)) ≤
      8 * r * q.inclination ^ 2 := by
  let : IsFiniteMeasure (volume.restrict q.closedTile) :=
    isFiniteMeasure_restrict.mpr (by simp)
  let f (z : Point) (t : ℝ) := extraSquareTest r (z + v t)
  have fi : Integrable (Function.uncurry f)
      ((volume.restrict q.closedTile).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    have mv : Measurable (fun x : Point × ℝ => x.1 + v x.2) :=
      measurable_fst.add (hv.measurable.comp measurable_snd)
    have mw := measurable_weight r
    apply Integrable.of_bound
      ((mw.comp mv.fst).mul (mw.comp mv.snd)).aestronglyMeasurable 4
    refine ae_of_all _ fun x => ?_
    obtain ⟨nn,ub⟩ := weight_range hu (x.1 + v x.2).1
    obtain ⟨nn',ub'⟩ := weight_range hu (x.1 + v x.2).2
    simp only [Pi.mul_apply, Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg nn nn')]
    exact (mul_le_mul ub ub' nn' (by norm_num)).trans (by norm_num)
  rw [integral_integral_swap (f := f) fi, sub_le_comm]
  have bd (t : ℝ) : 1 - 8 * r * q.inclination ^ 2 ≤ ∫ z in q.closedTile, f z t := by
    have sub : (fun z => z + v t) ⁻¹' (q.translate (v t)).closedTile = q.closedTile := by
      ext z
      simp
    have eq := (measurePreserving_add_right (volume.prod volume) (v t)).setIntegral_preimage_emb
      (Homeomorph.addRight (v t)).measurableEmbedding (extraSquareTest r)
      (q.translate (v t)).closedTile
    rw [sub] at eq
    unfold f
    rw [Measure.volume_eq_prod, eq, sub_le_comm, ← Measure.volume_eq_prod]
    exact AboveInt.one_sub_integral_extraSquareTest_le_sq _ hr hu
  have h := integral_mono (integrable_const _) fi.integral_prod_right bd
  simpa only [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc,
    sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul, Function.uncurry] using h

theorem marginals (hr : 0 ≤ r) (hu : r ≤ 1 / 2) (q : UnitSquare) :
    1 - (∫ z in q.closedTile, retainedWeight r z.1) ≤ 8 * r * q.inclination ^ 2 ∧
    1 - (∫ z in q.closedTile, retainedWeight r z.2) ≤ 8 * r * q.inclination ^ 2 := by
  constructor
  · simpa only [extraSquareTest, Prod.fst_add, Prod.snd_add, add_zero, integral_const_mul,
      weight_mean hr hu, mul_one] using
      translated_average hr hu q (fun t => (0, t)) (by fun_prop)
  · simpa only [extraSquareTest, Prod.fst_add, Prod.snd_add, add_zero, integral_mul_const,
      weight_mean hr hu, one_mul] using
      translated_average hr hu q (fun t => (t, 0)) (by fun_prop)

/-- The frozen test is a convex combination of the two marginal tests,
their joint test and zero. The bound holds for every inclination. -/
theorem frozen (hr : 0 ≤ r) (hu : r ≤ 1 / 2) (q : UnitSquare) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    (∫ z in q.closedTile, slitTest r (fun _ => a) (fun _ => b) z) ≤
      8 * r * q.inclination ^ 2 := by
  let : IsFiniteMeasure (volume.restrict q.closedTile) :=
    isFiniteMeasure_restrict.mpr (by simp)
  let f (z : Point) := retainedWeight r z.1
  let g (z : Point) := retainedWeight r z.2
  have bounded (x : ℝ) : ‖retainedWeight r x‖ ≤ 2 := by
    obtain ⟨l,u⟩ := weight_range hu x
    rwa [Real.norm_eq_abs, abs_of_nonneg l]
  have fi : IntegrableOn f q.closedTile := Integrable.of_bound
    ((measurable_weight r).comp measurable_fst).aestronglyMeasurable 2
    (ae_of_all _ fun z => bounded z.1)
  have gi : IntegrableOn g q.closedTile := Integrable.of_bound
    ((measurable_weight r).comp measurable_snd).aestronglyMeasurable 2
    (ae_of_all _ fun z => bounded z.2)
  have ji : IntegrableOn (extraSquareTest r) q.closedTile := by
    apply Integrable.of_bound
      (((measurable_weight r).comp measurable_fst).mul
        ((measurable_weight r).comp measurable_snd)).aestronglyMeasurable 4
    refine ae_of_all _ fun z => ?_
    simp only [Pi.mul_apply, Function.comp_apply, norm_mul]
    exact (mul_le_mul (bounded _) (bounded _) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have eq : slitTest r (fun _ => a) (fun _ => b) = fun z =>
      a * (1 - b) * (1 - f z) + (1 - a) * b * (1 - g z) +
      a * b * (1 - extraSquareTest r z) := by
    ext z
    unfold slitTest signal f g extraSquareTest
    ring
  have ci : IntegrableOn (fun _ : Point => (1 : ℝ)) q.closedTile := integrable_const _
  have xi := (ci.sub fi).const_mul (a * (1 - b))
  have yi := (ci.sub gi).const_mul ((1 - a) * b)
  have zi := (ci.sub ji).const_mul (a * b)
  have xy : IntegrableOn (fun z => a * (1 - b) * (1 - f z) + (1 - a) * b * (1 - g z))
      q.closedTile := xi.add yi
  simp only [Pi.sub_apply] at xi yi zi
  rw [eq, integral_add xy zi, integral_add xi yi, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_sub ci fi, integral_sub ci gi,
    integral_sub ci ji, setIntegral_const, measureReal_def, q.volume_closedTile,
    ENNReal.toReal_one, one_smul]
  obtain ⟨x,y⟩ := marginals hr hu q
  have z := AboveInt.one_sub_integral_extraSquareTest_le_sq q hr hu
  have ac := sub_nonneg.mpr ha.2
  have bc := sub_nonneg.mpr hb.2
  unfold f g
  linarith only [mul_le_mul_of_nonneg_left x (mul_nonneg ha.1 bc),
    mul_le_mul_of_nonneg_left y (mul_nonneg ac hb.1),
    mul_le_mul_of_nonneg_left z (mul_nonneg ha.1 hb.1),
    mul_nonneg (mul_nonneg ac bc) (show 0 ≤ 8 * r * q.inclination ^ 2 by positivity)]

end SquarePacking.WastedSpace.Transition
