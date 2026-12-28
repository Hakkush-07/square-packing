module

public import SquarePacking.WastedSpace.SharpWaste.Spans.SpanEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charge the positive jump at a pair of moving points

The profile slack is only charged when the actual difference is
at least the angle threshold. Its cost is proportional to the
integral of the absolute difference.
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


def endFee (L y : ℝ) (right : Bool) (H : ℝ) (z : Point) :=
  (edges (min y (remote L right)) (max y (remote L right))).indicator
    (fun _ => 2 * ENNReal.ofReal H) z.1

include c in
theorem ComparisonLine.jump_point (right : Bool)
    {V : ℝ → ℝ → ℝ} {E F : Point → ℝ≥0∞} {χ : ℝ → ℝ} {t slack rate : ℝ}
    (gate : SpanGate L y right χ)
    (paid : Pays (magnitude P.pinwheelCompletion δ (across d)) V χ
      (mask (η / x ^ 12) u) (mask (η / x ^ 12) (-u)) (2 * (p / x))
      (-stepSize (across d) right p) E F)
    (high : HighBound P (across d) δ M e α k slack V E)
    (flat : FlatPaths f G y p M α) (cut : 3 * α * e ≤ 2 * t) (cap : H ≤ k * e)
    (nt : 0 ≤ t) (nr : 0 ≤ rate) (price : slack ≤ rate * t)
    {z : Point} (ht : z.1 ∈ spanInterval L y right) (hz : z.2 ∈ G) :
    let X := alongAngle f y id z
    let Y := alongAngle f y (second d u right p) z
    2 * ENNReal.ofReal (jumpPart t X Y) ≤
      F (flight f.flow y (second d u right p) z) +
        (2 * ENNReal.ofReal rate * ENNReal.ofReal |Y-X| + endFee L y right H z) := by
  intro X Y
  by_cases jump : X < t ∧ 2*t ≤ Y
  case neg => simp [jumpPart,jump]
  have gap : t ≤ Y - X := by linarith only [jump.1,jump.2]
  rw [jumpPart,ite_eq_left jump,abs_of_nonneg (nt.trans gap)]
  have lo : 0 ≤ X := norm_nonneg _
  have hv := (c.launch right).step _ hz
  have hi : Y ≤ H := (c.paths.peak hz hv (c.room right ht)).2
  by_cases bad : z.1 ∈ edges (min y (remote L right)) (max y (remote L right))
  · unfold endFee
    rw [indicator_of_mem bad]
    exact le_add_left (le_add_left (mul_le_mul_right
      (ENNReal.ofReal_le_ofReal ((sub_le_self Y lo).trans hi)) _))
  obtain ⟨inside,active⟩ := gate.core _ ht bad
  let v := flight f.flow y (second d u right p) z
  have eq : magnitude P.pinwheelCompletion δ (across d) v = Y := flight_angle _ z
  have eligible' : eligible P (across d) M e α δ k ∅ v :=
    ⟨⟨inside,c.partner_inside right (z := z) hz⟩,notMem_empty _,
      flat _ hz _ hv _ (c.inside_time right ht),
      ⟨(cut.trans jump.2).trans_eq eq.symm,eq.le.trans (hi.trans cap)⟩⟩
  have k := paid z.1 v.2 (flight f.flow y id z).2 slack active
    (c.mask_step right ht hz) (high _ eligible')
  have free : ENNReal.ofReal slack ≤ ENNReal.ofReal rate * ENNReal.ofReal (Y-X) := by
    rw [← ENNReal.ofReal_mul nr]
    exact ENNReal.ofReal_le_ofReal (price.trans (mul_le_mul_of_nonneg_left gap nr))
  have eq' : magnitude P.pinwheelCompletion δ (across d) (flight f.flow y id z) = X :=
    flight_angle _ z
  change 2 * ENNReal.ofReal (magnitude _ _ _ v -
    magnitude _ _ _ (flight f.flow y id z)) ≤ F v + 2 * ENNReal.ofReal slack at k
  rw [eq,eq'] at k
  rw [mul_assoc]
  exact k.trans (add_le_add le_rfl (le_add_right (mul_le_mul_right free _)))

end SquarePacking.WastedSpace.SharpWaste.Spans
