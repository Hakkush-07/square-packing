module

public import SquarePacking.WastedSpace.SharpWaste.Spans.JointAngle
public import SquarePacking.WastedSpace.SharpWaste.Spans.PartnerError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrating the three terms of the secant estimate

The profile term can be left as an iterated integral. The other
terms are measurable in both variables and use the path measure.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

variable {I G : Set ℝ} {X Y : Point → ℝ} {A B : Point → ℝ≥0∞}

def iterated (I G : Set ℝ) (F : Point → ℝ≥0∞) :=
  ∫⁻ z in G, ∫⁻ t in I, F (t,z)

theorem iterated_eq (m : Measurable A) :
    iterated I G A = ∫⁻ z, A z ∂pathMeasure I G :=
  (lintegral_prod_symm _ m.aemeasurable).symm

theorem iterated_add (m : Measurable A) :
    iterated I G (fun z => A z + B z) = iterated I G A + iterated I G B := by
  unfold iterated
  have h (z : ℝ) : Measurable (fun t => A (t,z)) :=
    m.comp (measurable_id'.prodMk measurable_const)
  simp_rw [lintegral_add_left (h _)]
  exact lintegral_add_left m.lintegral_prod_left' _

theorem iterated_mul (r : ℝ) :
    iterated I G (fun z => ENNReal.ofReal r * A z) = ENNReal.ofReal r * iterated I G A := by
  simp only [iterated,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem jump_measurable (mx : Measurable X) (my : Measurable Y) (t : ℝ) :
    Measurable (fun z => ENNReal.ofReal (jumpPart t (X z) (Y z))) :=
  (Measurable.ite ((measurableSet_lt mx measurable_const).inter
    (measurableSet_le measurable_const my))
      (continuous_abs.measurable.comp (my.sub mx)) measurable_const).ennreal_ofReal

theorem joint_measurable (mx : Measurable X) (my : Measurable Y) (t : ℝ) :
    Measurable (fun z => ENNReal.ofReal (jointPart t (X z) (Y z))) :=
  (Measurable.ite ((measurableSet_le measurable_const mx).inter
    (measurableSet_le measurable_const my))
      (continuous_abs.measurable.comp (my.sub mx)) measurable_const).ennreal_ofReal

theorem secant_point {x y d M p t H : ℝ} (pd : 0 < d) (nm : 0 ≤ M) (le : p ≤ M)
    (nt : 0 ≤ t) (hx : x ∈ Icc 0 H) (hy : y ∈ Icc 0 H) (sh : H ≤ 1 / 2) :
    ENNReal.ofReal (weight d M) * ENNReal.ofReal (rise x y) ≤
    ENNReal.ofReal (d / 8 + t / 2) * ENNReal.ofReal (jumpPart t x y) +
    (ENNReal.ofReal (2 * t + 2 * H ^ 3) * ENNReal.ofReal |y-x| +
    ENNReal.ofReal H * (ENNReal.ofReal (jointPart t x y) + ENNReal.ofReal |y-p|)) := by
  have nh := hx.1.trans hx.2
  rw [← ENNReal.ofReal_mul (weight_range pd nm).1,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine (ENNReal.ofReal_le_ofReal (weighted_secant pd nm le nt hx hy sh)).trans ?_
  rw [add_assoc]
  apply (ENNReal.ofReal_add_le ..).trans
  apply add_le_add le_rfl
  apply (ENNReal.ofReal_add_le ..).trans
  apply add_le_add le_rfl
  rw [ENNReal.ofReal_mul nh]
  exact mul_le_mul_right ((ENNReal.ofReal_add_le ..).trans (add_le_add le_rfl
    (ENNReal.ofReal_le_ofReal (max_le (le_abs_self _) (abs_nonneg _))))) _

def pairMass (I G : Set ℝ) (X Y : Point → ℝ) (F : ℝ → ℝ → ℝ) :=
  ∫⁻ z, ENNReal.ofReal (F (X z) (Y z)) ∂pathMeasure I G

def difference (x y : ℝ) := |y - x|

/-- Integrate a secant estimate on the same pairs. The remainder need
not be jointly measurable, so leave it in the original order. -/
theorem integrate_rise (mx : Measurable X) (my : Measurable Y)
    {d t H u : ℝ} {M : ℝ → ℝ} {E : Point → ℝ≥0∞}
    (point : ∀ z ∈ G, ∀ l ∈ I, ENNReal.ofReal (weight d (M z)) *
        ENNReal.ofReal (rise (X (l, z)) (Y (l, z))) ≤
      ENNReal.ofReal (u / 8 + t / 2) * ENNReal.ofReal (jumpPart t (X (l, z)) (Y (l, z))) +
      (ENNReal.ofReal (2 * t + 2 * H ^ 3) * ENNReal.ofReal |Y (l, z) - X (l, z)| +
        ENNReal.ofReal H * (ENNReal.ofReal (jointPart t (X (l, z)) (Y (l, z))) + E (l, z))))
    (mi : MeasurableSet I) (mg : MeasurableSet G) :
    iterated I G (fun z => ENNReal.ofReal (weight d (M z.2)) *
        ENNReal.ofReal (rise (X z) (Y z))) ≤
      ENNReal.ofReal (u / 8 + t / 2) * pairMass I G X Y (jumpPart t) +
      (ENNReal.ofReal (2 * t + 2 * H ^ 3) * pairMass I G X Y difference +
        ENNReal.ofReal H * (pairMass I G X Y (jointPart t) +
          iterated I G E)) := by
  have a := jump_measurable mx my t
  have b : Measurable (fun z => ENNReal.ofReal (difference (X z) (Y z))) :=
    (continuous_abs.measurable.comp (my.sub mx)).ennreal_ofReal
  have c := joint_measurable mx my t
  have ma : Measurable (fun z => ENNReal.ofReal (u / 8 + t / 2) *
      ENNReal.ofReal (jumpPart t (X z) (Y z))) := measurable_const.mul a
  have mb : Measurable (fun z => ENNReal.ofReal (2 * t + 2 * H ^ 3) *
      ENNReal.ofReal (difference (X z) (Y z))) := measurable_const.mul b
  unfold pairMass
  rw [← iterated_eq a,← iterated_eq b,← iterated_eq c,← iterated_add c,
    ← iterated_mul,← iterated_mul,← iterated_mul,
    ← iterated_add mb,← iterated_add ma]
  refine setLIntegral_mono' mg fun z hz => setLIntegral_mono' mi fun l hl => ?_
  exact point z hz l hl

theorem secant_total (mx : Measurable X) (my : Measurable Y)
    {d t H : ℝ} {M : ℝ → ℝ} {P : Point → ℝ} (pd : 0 < d) (nt : 0 ≤ t) (sh : H ≤ 1 / 2)
    (angles : ∀ z ∈ G, ∀ l ∈ I, 0 ≤ M z ∧ P (l, z) ≤ M z ∧
      X (l, z) ∈ Icc 0 H ∧ Y (l, z) ∈ Icc 0 H) (mi : MeasurableSet I) (mg : MeasurableSet G) :
    iterated I G (fun z => ENNReal.ofReal (weight d (M z.2)) *
        ENNReal.ofReal (rise (X z) (Y z))) ≤
      ENNReal.ofReal (d / 8 + t / 2) * pairMass I G X Y (jumpPart t) +
      (ENNReal.ofReal (2 * t + 2 * H ^ 3) * pairMass I G X Y difference +
        ENNReal.ofReal H * (pairMass I G X Y (jointPart t) +
          iterated I G (fun z => ENNReal.ofReal |Y z - P z|))) := by
  refine integrate_rise mx my (fun z hz l hl => ?_) mi mg
  obtain ⟨nm,le,hx,hy⟩ := angles z hz l hl
  exact secant_point pd nm le nt hx hy sh
end SquarePacking.WastedSpace.SharpWaste.Spans
