module

public import SquarePacking.WastedSpace.SharpWaste.Gap.PathFee
public import SquarePacking.WastedSpace.SharpWaste.Spans.SpanGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The signed phase gain and the actual length of high tiles
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real

variable {n : ℕ} {L δ x γ t s r y p H B : ℝ} {P : Packing (Fin n) L L}
    {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s}
    {w : Point → ℝ≥0∞} {cost : ℝ → ℝ}

/-- Width in the longitudinal coordinate, prior to normalization. -/
def spanWidth {v : Point → ℝ} (P : Packing (Fin n) L L) (d : TransportDirection)
    (F : TransverseFlow v s) (γ y : ℝ) (right : Bool) (z : ℝ) :=
  ∫ u in spanInterval L y right, high P d γ (move F y u z,u)

theorem spanWidth_nonneg {v : Point → ℝ} (P : Packing (Fin n) L L) (d : TransportDirection)
    (F : TransverseFlow v s) (γ y : ℝ) (right : Bool) (z : ℝ) :
    0 ≤ spanWidth P d F γ y right z := by
  apply integral_nonneg
  intro u
  simp only [high,highBit]
  split <;> simp

theorem spanWidth_measurable {v : Point → ℝ} (P : Packing (Fin n) L L) (d : TransportDirection)
    (F : TransverseFlow v s) (hv : ContDiff ℝ 1 v) (γ y : ℝ) (right : Bool) :
    Measurable (spanWidth P d F γ y right) := by
  have m : Measurable (Function.uncurry fun z u => high P d γ (move F y u z,u)) :=
    (high_measurable P d γ).comp (measurable_swap.comp
      ((flight_measurable (F := F) (y := y) hv measurable_id).comp measurable_swap))
  exact (m.stronglyMeasurable.integral_prod_right' (ν := volume.restrict
    (spanInterval L y right))).measurable

def pathSource {v : Point → ℝ} (F : TransverseFlow v s) (q : Point → ℝ) (y z u : ℝ) :=
  q (move F y u z,u)

/-- Identity before comparing two paths. The exterior times are
oppositely ordered, while both widths are ordinary nonnegative lengths. -/
theorem split_source (hp : 0 < δ) (hs : δ ≤ slopeCutoffAngle) (hy : y ∈ Icc 0 L)
    (right : Bool) (z : ℝ) :
    let g := pathSource F (remainderAt P δ γ d) y z
    IntegrableOn g (spanInterval L y right) ∧
    phaseGain F y (remote L right) z =
      directed right ((1 - cos γ) * spanWidth P d F γ y right z +
        ∫ u in spanInterval L y right, g u) := by
  intro g
  let tile := P.pinwheelCompletion
  let k := F.label (z,y)
  let j := fun u => (F.position u k,u)
  let q := fun u => windowSource tile δ d (j u)
  let a := fun u => high P d γ (j u)
  let I := spanInterval L y right
  have hl := hy.1.trans hy.2
  have cj : Continuous j := (F.continuous_trajectory k).prodMk continuous_id'
  have cq : Continuous q :=
    (window_source_regular (P.pinwheelCompletion_disjoint hl hl) hp hs d).1.continuous.comp cj
  have iq : Integrable q (volume.restrict I) := cq.integrableOn_Icc
  have ia : Integrable a (volume.restrict I) := by
    refine (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).mono'
      ((high_measurable P d γ).comp cj.measurable).aestronglyMeasurable ?_
    apply ae_of_all
    intro u
    simp only [a,high,highBit]
    split <;> simp
  have ih := ia.const_mul (1 - cos γ)
  refine ⟨iq.sub ih,?_⟩
  unfold phaseGain sourceIntegral
  rw [intervalIntegral.integral_interval_sub_left (cq.intervalIntegrable ..)
    (cq.intervalIntegrable ..)]
  refine (directed_integral hy right q).trans (congrArg (directed right) ?_)
  change (∫ u in I, q u) = (1 - cos γ) * (∫ u in I, a u) +
    ∫ u in I, q u - (1 - cos γ) * a u
  rw [integral_sub iq ih,integral_const_mul,add_sub_cancel]

theorem compare_widths (hp : 0 < δ) (hs : δ ≤ slopeCutoffAngle) (hy : y ∈ Icc 0 L)
    (right : Bool) (i : spanInterval L y right ⊆ Icc s r)
    (mw : Measurable w) (ctrl : WidthCost P δ γ d p w) (nh : 0 ≤ H)
    {a b : ℝ} (ca : toll F w y r a ≤ ENNReal.ofReal H)
    (cb : toll F w y r b ≤ ENNReal.ofReal H)
    (close : ∀ u ∈ Icc s r, |move F y u a - move F y u b| ≤ 3 * p) :
    let g := phaseGain F y (remote L right)
    let D := spanWidth P d F γ y right
    |g a - g b - directed right ((1 - cos γ) * (D a - D b))| ≤ 2 * H := by
  let I := spanInterval L y right
  let q := pathSource F (remainderAt P δ γ d) y
  have m (z) : Measurable (fun u => w (move F y u z,u)) :=
    mw.comp (((F.continuous_trajectory (F.label (z,y))).prodMk continuous_id').measurable)
  obtain ⟨ia,ea⟩ := split_source (F := F) (γ := γ) hp hs hy right a
  obtain ⟨ib,eb⟩ := split_source (F := F) (γ := γ) hp hs hy right b
  have bound : |(∫ u in I, q a u) - ∫ u in I, q b u| ≤ 2 * H := by
    rw [← integral_sub ia ib,← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ← Real.eNorm_eq_ofReal_abs]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [two_mul,ENNReal.ofReal_add nh nh]
    refine (lintegral_mono_set i).trans ?_
    apply le_trans _ (add_le_add ca cb)
    unfold toll
    rw [← lintegral_add_left (m a)]
    apply setLIntegral_mono' measurableSet_Icc
    intro u hu
    rw [Real.eNorm_eq_ofReal_abs]
    exact ctrl _ _ _ (close u hu)
  dsimp only
  rw [ea,eb]
  unfold q I at bound
  cases right <;> simp only [directed,Bool.false_eq_true,ite_true,ite_false] at * <;>
    rw [abs_le] at bound ⊢ <;> constructor <;> linarith only [bound.1,bound.2]

end SquarePacking.WastedSpace.SharpWaste.Gap
