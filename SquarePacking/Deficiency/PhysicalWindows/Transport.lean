module

public import SquarePacking.Deficiency.PhysicalWindows.Test
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transport of both phase moments with one rotation -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.PhysicalWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ} {Q : Tube tile δ}

def drift (Q : Tube tile δ) (t : ℝ) := sourceIntegral Q.F t (windowSource tile δ Q.d)

def phaseLoss (Q : Tube tile δ) (t : ℝ) :=
  pathResidual (phaseSection tile Q.d Q.anchor) (phaseSection tile Q.d t)
    (Q.F.position t) (drift Q t)

def sourceCost (Q : Tube tile δ) :=
  windowCost Q.F Q.a Q.b Q.l Q.r (windowSource tile δ Q.d)

theorem loss_integrable (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ slopeCutoffAngle) (Q : Tube tile δ) (t : ℝ) :
    IntegrableOn (phaseLoss Q t) (Icc Q.a Q.b) := by
  have cf : Continuous (Q.F.position t) :=
    Q.F.continuous_position.comp (continuous_const.prodMk continuous_id')
  have cq : Continuous (drift Q t) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y u => windowSource tile δ Q.d (Q.F.position u y, u))
    exact (window_source_regular hd hp hs Q.d).1.continuous.comp
      ((Q.F.continuous_position.comp continuous_swap).prodMk continuous_snd)
  apply (integrableOn_const (C := (2 : ℝ)) measure_Icc_lt_top.ne).mono'
    (((((measurable_phaseSection hd Q.d t).comp cf.measurable).mul
      (continuous_gridPhase.comp cq).measurable).sub
        (measurable_phaseSection hd Q.d Q.anchor)).norm.aestronglyMeasurable)
  refine ae_of_all _ fun y => ?_
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_sub_le ..).trans_eq (by norm_num [norm_phaseSection, norm_mul])

theorem Test.transport {g : ℝ → ℝ} {V U t : ℝ}
    (W : Test g Q.D U V) (pv : 0 ≤ V)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ slopeCutoffAngle) (data : Q.Basic)
    (pu : 0 < U) (width : Q.b - Q.a = U) (ht : t ∈ Icc Q.l Q.r) :
    ‖moment g (signal Q t) * gridPhase (drift Q t Q.a) - moment g (signal Q Q.anchor)‖ ≤
      V * (2 * distortion Q + (∫ y in Icc Q.a Q.b, phaseLoss Q t y) +
        8 * U * sourceCost Q) := by
  have hs' : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  obtain ⟨_, _, flow⟩ := packing_flow
  have cv := (flow tile hd hp hs' Q.d).1
  have cf := (window_source_regular hd hp hs Q.d).1
  obtain ⟨J, ij, _, mass, bound⟩ := window_distortion Q.F cv Q.a Q.b data.anchor
  obtain ⟨it, eqt⟩ := W.pull hd cv (data.room t ht)
  obtain ⟨ia, eqa⟩ := W.pull hd cv (data.room _ data.anchor)
  have il := loss_integrable hd hp hs Q t
  let E := 8 * sourceCost Q + distortion Q / U
  have ie : IntegrableOn (fun _ : ℝ => E) (Icc Q.a Q.b) :=
    integrableOn_const measure_Icc_lt_top.ne
  have i0 : IntegrableOn (fun y => J y + phaseLoss Q t y) (Icc Q.a Q.b) := ij.add il
  have i1 : IntegrableOn (fun y => J y + phaseLoss Q t y + E) (Icc Q.a Q.b) := i0.add ie
  have total : (∫ y in Icc Q.a Q.b, V * (J y + phaseLoss Q t y + E)) =
      V * (2 * distortion Q + (∫ y in Icc Q.a Q.b, phaseLoss Q t y) +
        8 * U * sourceCost Q) := by
    rw [integral_const_mul, integral_add i0 ie, integral_add ij il, mass,
      setIntegral_const, smul_eq_mul, Real.volume_real_Icc, width, max_eq_left pu.le]
    unfold E distortion
    field_simp
    ring
  rw [eqt, eqa, ← integral_mul_const, ← integral_sub (it.mul_const _) ia, ← total]
  apply norm_integral_le_of_norm_le (i1.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  have move : |Q.F.position t y - Q.F.position t Q.a - (y - Q.a)| ≤ distortion Q := by
    rw [sub_sub_sub_comm]
    exact (position_variation Q.F cv t hy).trans (tube_le_window Q.F cv data.order data.anchor ht)
  have src : |drift Q t y - drift Q t Q.a| ≤ sourceCost Q :=
    (source_variation Q.F t cf hy).trans (tube_le_window Q.F cf data.order data.anchor ht)
  simp only [sample, Q.F.jacobian_initial, Complex.ofReal_one, one_mul, Q.F.initial]
  apply (test_error (norm_phaseSection ..) (norm_phaseSection ..)
    (p := drift Q t Q.a) (q := drift Q t y) (W.size _)).trans
  have w := (W.lip ..).trans (mul_le_mul_of_nonneg_left move (div_nonneg pv pu.le))
  have h := mul_le_mul_of_nonneg_left
    (add_le_add (bound t ht y) (add_le_add (le_refl (phaseLoss Q t y))
      (mul_le_mul_of_nonneg_left src (by norm_num : (0 : ℝ) ≤ 8)))) pv
  apply (add_le_add h w).trans_eq
  unfold E
  ring

/-- The price per unit of test size is uniform over the whole lifetime. -/
theorem moments :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
    ∀ {ι : Type} {tile : ι → UnitSquare} {δ U : ℝ} (Q : Tube tile δ),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      0 < δ → δ ≤ slopeCutoffAngle → Q.Basic → 0 < U → Q.b - Q.a = U →
      Q.tilt A ≤ δ / 2 → ∀ t ∈ Icc Q.l Q.r, ∀ {g V}, Test g Q.D U V → 0 ≤ V →
      ‖moment g (signal Q t) * gridPhase (drift Q t Q.a) - moment g (signal Q Q.anchor)‖ ≤
        V * (C * (1 + U * Q.tilt A) * Q.budget) := by
  obtain ⟨C, A, pc, pa, cost⟩ := packing_window_costs
  refine ⟨8 * C, A, by positivity, pa, ?_⟩
  intro ι tile δ U Q hd hp hs data pu width low t ht g V W pv
  have wide (u) (hu : u ∈ Icc Q.l Q.r) :
      Q.F.position u Q.a + 3 ≤ Q.F.position u Q.b := by
    have h := data.room _ hu
    unfold Tube.width at h
    linarith [data.wide]
  obtain ⟨v, f, r⟩ := cost tile hd hp hs Q.d Q.F data.order data.time data.anchor wide low t ht
  apply (W.transport pv hd hp hs data pu width ht).trans
  apply mul_le_mul_of_nonneg_left _ pv
  change distortion Q ≤ C * Q.budget at v
  change sourceCost Q ≤ C * Q.tilt A * Q.budget at f
  change (∫ y in Icc Q.a Q.b, phaseLoss Q t y) ≤ C * Q.budget at r
  linarith only [v, r, mul_le_mul_of_nonneg_left f pu.le,
    mul_nonneg pc.le (budget_nn Q (data.anchor.1.trans data.anchor.2))]

end SquarePacking.Deficiency.PhysicalWindows
