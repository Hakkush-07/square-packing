module

public import SquarePacking.WastedSpace.SharpWaste.Spans.PhaseMoment
public import SquarePacking.WastedSpace.SharpWaste.Spans.WrapIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A weighted lower estimate with integrated phase error

Retain all heights, including those with a large phase error. A cost
of at least 1/8 already pays for the whole target at such a height. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallShift

open WastedSpace.SharpWaste

open Spans

variable {I G : Set ℝ} {p d H : ℝ}

private theorem one_height {u v : ℝ → ℝ} (mi : MeasurableSet I)
    (iu : IntegrableOn (fun t => (Real.cos (u t))⁻¹ - 1) I)
    (iv : IntegrableOn (fun t => (Real.cos (v t))⁻¹ - 1) I)
    (nh : 0 ≤ H) (sh : H ≤ 1 / 2) (bounds : ∀ t ∈ I, u t ∈ Icc 0 H ∧ v t ∈ Icc 0 H)
    (pp : 0 < p) (sp : p ≤ 1 / 8) :
    let x := ∫ t in I, (Real.cos (u t))⁻¹ - 1
    let y := ∫ t in I, (Real.cos (v t))⁻¹ - 1
    ENNReal.ofReal p ≤ (∫⁻ t in I, ENNReal.ofReal (rise (u t) (v t))) +
      (ENNReal.ofReal (1 / 4) * ENNReal.ofReal (4 * integerDistance (y - x - p)) +
      ENNReal.ofReal (4 * p * H) * ∫⁻ t in I, ENNReal.ofReal |v t - u t|) := by
  intro x y
  let err := 4 * integerDistance (y - x - p)
  have nn : 0 ≤ err := mul_nonneg (by norm_num) (abs_nonneg _)
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
    show 1 / 4 * (4 * integerDistance (y - x - p)) = err / 4 by unfold err; ring]
  by_cases small : err ≤ 1 / 2
  · rw [← add_assoc]
    exact wrap_integral (right := true) mi iu iv nh sh bounds (E := err) le_rfl
      pp.le le_rfl (by linarith) nn small
  exact le_add_left (le_add_right (ENNReal.ofReal_le_ofReal (by linarith)))

/-- Integrated form of the wrap inequality for a constant target.
The cost is the actual integral of the modulo-one error. -/
theorem weighted_lower {X Y : Point → ℝ} {M V : ℝ → ℝ}
    (mx : Measurable X) (my : Measurable Y) (mm : Measurable M)
    (mi : MeasurableSet I) (mg : MeasurableSet G) (pd : 0 < d) (pp : 0 < p)
    (sp : p ≤ 1 / 8) (nh : 0 ≤ H) (sh : H ≤ 1 / 2)
    (peak : ∀ z ∈ G, 0 ≤ M z)
    (angles : ∀ z ∈ G, ∀ t ∈ I, X (t, z) ∈ Icc 0 H ∧ Y (t, z) ∈ Icc 0 H)
    (inputs : ∀ z ∈ G,
      IntegrableOn (fun t => (Real.cos (X (t, z)))⁻¹ - 1) I ∧
      IntegrableOn (fun t => (Real.cos (Y (t, z)))⁻¹ - 1) I ∧
      V z = (∫ t in I, (Real.cos (Y (t, z)))⁻¹ - 1) - ∫ t in I, (Real.cos (X (t, z)))⁻¹ - 1) :
    ENNReal.ofReal p * volume G ≤
      ENNReal.ofReal (p / d) * (∫⁻ z in G, ENNReal.ofReal (M z)) +
      (iterated I G (fun z => ENNReal.ofReal (weight d (M z.2)) *
        ENNReal.ofReal (rise (X z) (Y z))) +
      (ENNReal.ofReal (1 / 4) * (∫⁻ z in G, ENNReal.ofReal (4 * integerDistance (V z - p))) +
        ENNReal.ofReal (4 * p * H) * pairMass I G X Y Spans.difference)) := by
  have md : Measurable (fun z => ENNReal.ofReal (Spans.difference (X z) (Y z))) :=
    (continuous_abs.measurable.comp (my.sub mx)).ennreal_ofReal
  have mcost : Measurable (fun z => ENNReal.ofReal (4 * p * H) *
      ∫⁻ t in I, ENNReal.ofReal (Spans.difference (X (t, z)) (Y (t, z)))) :=
    measurable_const.mul md.lintegral_prod_left'
  have mr : Measurable (fun z => ENNReal.ofReal (weight d (M z.2)) *
      ENNReal.ofReal (rise (X z) (Y z))) := by
    unfold weight rise
    fun_prop
  have mv : Measurable (fun z => ENNReal.ofReal (p / d) * ENNReal.ofReal (M z)) :=
    measurable_const.mul mm.ennreal_ofReal
  unfold pairMass
  rw [← iterated_eq md]
  unfold iterated
  rw [← setLIntegral_const, ← lintegral_const_mul' (ENNReal.ofReal (4 * p * H)) _
      ENNReal.ofReal_ne_top, ← lintegral_const_mul' (ENNReal.ofReal (1 / 4)) _
      ENNReal.ofReal_ne_top, ← lintegral_add_right _ mcost, ← lintegral_add_left
      mr.lintegral_prod_left', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left mv]
  apply setLIntegral_mono' mg
  intro z hz
  obtain ⟨iu, iv, eq⟩ := inputs z hz
  have pay := one_height (u := fun t => X (t, z)) (v := fun t => Y (t, z))
    mi iu iv nh sh (angles z hz) pp sp
  have use := phase_weight (p := p) (C := p) (z := 1) pp zero_le_one
    (by rw [mul_one]) (peak z hz) pd ((congrArg ENNReal.ofReal (mul_one p)).le.trans
      (show ENNReal.ofReal p ≤ _ + _ from pay))
  dsimp only
  rw [eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simpa only [one_pow, ENNReal.ofReal_one, mul_one, div_self pp.ne', one_mul,
    Spans.difference] using use

end SquarePacking.Deficiency.WallShift
