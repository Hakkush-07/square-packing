module

public import SquarePacking.WastedSpace.SharpWaste.Spans.JumpPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The path integral of the large jumps

The density is pulled back once along the second trajectory. The
slack uses the absolute difference of both trajectories.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z}
    {x p y a b T η ε σ H B : ℝ} {u g w cost : ℝ → ℝ} {S G : Set ℝ}
    (c : ComparisonLine f u g w cost S G x y a b T η ε σ p H)


theorem end_fee_integral (L y H : ℝ) (right : Bool) (G : Set ℝ) :
    (∫⁻ z, endFee L y right H z ∂pathMeasure (spanInterval L y right) G) ≤
      2 * ENNReal.ofReal H * ENNReal.ofReal 10 * volume G := by
  let D := edges (min y (remote L right)) (max y (remote L right))
  have m : Measurable (endFee L y right H) :=
    (measurable_const.indicator (edges_small _ _).1).comp measurable_fst
  have a : (∫⁻ l in spanInterval L y right, D.indicator
      (fun _ => 2 * ENNReal.ofReal H) l) ≤ 2 * ENNReal.ofReal H * ENNReal.ofReal 10 := by
    apply (setLIntegral_le_lintegral _ _).trans
    rw [lintegral_indicator (edges_small _ _).1,setLIntegral_const]
    exact mul_le_mul_right (edges_small _ _).2 _
  rw [← iterated_eq m,← setLIntegral_const]
  exact lintegral_mono fun _ => a

include c in
theorem ComparisonLine.jump_integral (right : Bool)
    {V : ℝ → ℝ → ℝ} {E F : Point → ℝ≥0∞} {χ : ℝ → ℝ} {t slack rate : ℝ}
    (gate : SpanGate L y right χ)
    (paid : Pays (magnitude P.pinwheelCompletion δ (across d)) V χ
      (mask (η / x ^ 12) u) (mask (η / x ^ 12) (-u)) (2 * (p / x))
      (-stepSize (across d) right p) E F)
    (high : HighBound P (across d) δ M e α k slack V E)
    (flat : FlatPaths f G y p M α) (cut : 3 * α * e ≤ 2 * t) (cap : H ≤ k * e)
    (nt : 0 ≤ t) (nr : 0 ≤ rate) (price : slack ≤ rate * t)
    (mf : Measurable F) {priceF : ℝ≥0∞} (pf : (∫⁻ z, F z) ≤ priceF) :
    2 * pathMass f G u y p right (jumpPart t) ≤
      ENNReal.ofReal (1 + 4 * H) * priceF +
        (2 * ENNReal.ofReal rate * ENNReal.ofReal (18 * lineFactor * p * P.waste) +
        2 * ENNReal.ofReal H * ENNReal.ofReal 10 * ENNReal.ofReal (4 * σ / η ^ 2 * x ^ 24)) := by
  let ν := pathMeasure (spanInterval L y right) G
  let v := second d u right p
  let X := alongAngle f y id
  let Y := alongAngle f y v
  have mv := (c.launch right).measurable
  have ma : Measurable (fun z => F (flight f.flow y v z)) :=
    mf.comp (flight_measurable c.paths.smooth mv)
  have mb : Measurable (fun z => 2 * ENNReal.ofReal rate * ENNReal.ofReal |Y z - X z|) :=
    measurable_const.mul (continuous_abs.measurable.comp
      ((c.angle_measurable mv).sub (c.angle_measurable measurable_id))).ennreal_ofReal
  have a : (∫⁻ z, 2 * ENNReal.ofReal (jumpPart t (X z) (Y z)) ∂ν) ≤
      ∫⁻ z, F (flight f.flow y v z) +
        (2 * ENNReal.ofReal rate * ENNReal.ofReal |Y z - X z| + endFee L y right H z) ∂ν := by
    apply lintegral_mono_ae
    filter_upwards [path_mem (I := spanInterval L y right) measurableSet_uIcc
      c.paths.measurable] with z hz
    exact c.jump_point right gate paid high flat cut cap nt nr price hz.1 hz.2
  rw [lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞),lintegral_add_left ma,
    lintegral_add_left mb,lintegral_const_mul' _ _
      (ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞) ENNReal.ofReal_ne_top)] at a
  exact a.trans (add_le_add
    ((c.paths.area (c.launch right) c.sample c.peak measurableSet_uIcc
      (c.room right) mf).trans (mul_le_mul_right pf _))
    (add_le_add (mul_le_mul_right (c.pair_difference right) _)
      ((end_fee_integral L y H right G).trans
        (mul_le_mul_right ((measure_mono c.paths.subset).trans c.line.size) _))))

end SquarePacking.WastedSpace.SharpWaste.Spans
