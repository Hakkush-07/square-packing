module

public import SquarePacking.WastedSpace.SharpWaste.Spans.PairCoordinates
public import SquarePacking.WastedSpace.SharpWaste.Spans.Weighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The part of the secant integral with two large angles

Restrict the joint path measure to the two thresholds. Each
marginal still pays just the single path distortion.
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


def jointSet (t : ℝ) (X Y : Point → ℝ) := {z | t ≤ X z ∧ 2 * t ≤ Y z}

theorem joint_set_integral {X Y : Point → ℝ} (mx : Measurable X) (my : Measurable Y)
    (t : ℝ) (ν : Measure Point) :
    (∫⁻ z, ENNReal.ofReal (jointPart t (X z) (Y z)) ∂ν) =
      ∫⁻ z in jointSet t X Y, ENNReal.ofReal |Y z - X z| ∂ν := by
  have ms : MeasurableSet (jointSet t X Y) :=
    (measurableSet_le measurable_const mx).inter (measurableSet_le measurable_const my)
  rw [← lintegral_indicator ms]
  apply lintegral_congr
  intro z
  by_cases h : t ≤ X z ∧ 2 * t ≤ Y z <;> simp [jointPart,indicator,jointSet,h]

include c in
theorem ComparisonLine.joint_angle (right : Bool) {m v t ζ : ℝ} (nt : 0 ≤ t)
    (flat : FlatPaths f G y p m v) (height : H ≤ B * e)
    (cut : 3 * v * e ≤ t) (space : p ≤ 1 / e ^ 2)
    (limit : let Q := (sectionBoard P (across d)).pinwheelCompletion
             let q := fun z => ‖capField Q δ z‖
             PairLimit q (fun z => q z ∈ Icc (3 * v * e) (B * e) ∧ horizontalFlat Q m e v z)
               (3 / e ^ 2) (ENNReal.ofReal (ζ * P.waste / e ^ 2))) :
    (∫⁻ z, ENNReal.ofReal (jointPart t (alongAngle f y id z)
      (alongAngle f y (second d u right p) z)) ∂pathMeasure (spanInterval L y right) G) ≤
      2 * ENNReal.ofReal (1 + 4 * H) * ENNReal.ofReal (ζ * P.waste / e ^ 2) := by
  have hx := launch_id c.paths.measurable p
  have hy := c.launch right
  have mx := c.angle_measurable hx.measurable
  have my := c.angle_measurable hy.measurable
  rw [joint_set_integral mx my]
  have ms : MeasurableSet (jointSet t (alongAngle f y id)
      (alongAngle f y (second d u right p))) :=
    (measurableSet_le measurable_const mx).inter (measurableSet_le measurable_const my)
  let Q := sectionBoard P (across d)
  have hl := c.inner.1.trans c.inner.2
  have hs : δ ≤ Real.pi / 8 := by
    have h := c.small
    unfold slopeCutoffAngle at h
    linarith [Real.pi_pos]
  have mq := (field_regular (Q.pinwheelCompletion_disjoint hl hl) c.pos hs).1.norm.measurable
  have px := c.paths.map_le hx c.sample c.peak measurableSet_uIcc (c.room right)
  have py := c.paths.map_le hy c.sample c.peak measurableSet_uIcc (c.room right)
  have h := push_pair (q := fun z => ‖capField Q.pinwheelCompletion δ z‖)
    (valid := fun z => ‖capField Q.pinwheelCompletion δ z‖ ∈ Icc (3*v*e) (B*e) ∧
      horizontalFlat Q.pinwheelCompletion m e v z) (D := 3/e^2)
    (A := jointSet t (alongAngle f y id)
      (alongAngle f y (second d u right p))) limit mq
    (flight_measurable c.paths.smooth hx.measurable)
    (flight_measurable c.paths.smooth hy.measurable) px py (coords_volume L (across d))
    ((coords_injective ..).comp (flight_injective ..)) (by
      filter_upwards [ae_restrict_mem ms,ae_restrict_of_ae
        (path_mem (I := spanInterval L y right) measurableSet_uIcc c.paths.measurable)]
        with z angles hz
      have ht := c.room right hz.1
      have inside := c.inside_time right hz.1
      have lo := hx.step _ hz.2
      have hi := hy.step _ hz.2
      have gap := c.paths.spacing hy c.sample c.step (by linarith [c.large]) ht hz.2
      have eq := coords_spacing (L := L) (across d) (x := flight f.flow y id z)
        (y := flight f.flow y (second d u right p) z) rfl
      unfold Q
      refine ⟨⟨?_,flat _ hz.2 _ lo _ inside⟩,⟨?_,flat _ hz.2 _ hi _ inside⟩,eq.1,?_⟩
      · rw [coords_angle]
        exact ⟨cut.trans angles.1,(c.paths.peak hz.2 lo ht).2.trans height⟩
      · rw [coords_angle]
        exact ⟨cut.trans ((show t ≤ 2*t by linarith).trans angles.2),
          (c.paths.peak hz.2 hi ht).2.trans height⟩
      rw [eq.2]
      exact gap.2.trans (by rw [div_eq_mul_one_div]
                            exact mul_le_mul_of_nonneg_left space (by norm_num)))
  simpa only [spanInterval,Q,coords_angle] using h

end SquarePacking.WastedSpace.SharpWaste.Spans
