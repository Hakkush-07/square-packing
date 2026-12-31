module

public import SquarePacking.SquareCovering.Sharp.SpanBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Add both span charges without duplicating variation at the column -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Spans
open scoped Interval

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s r a p H K W B : ℝ}
    {F : TransverseFlow (TransportDirection.horizontal.sectionVelocity (speed t L δ)) s}
    {D : ℝ → ℝ} {I : Finset ℤ} {ends : Bool → ℝ} {S : Set ℝ} {right : Bool}
    {w : ℝ → ℝ} {J Δ T η A ε σ ρ : ℝ}
variable {Q : ↥I → WindowProfile} {μ : ℝ} {Y : ℝ → ℝ} {U : Set ℝ}

open WastedSpace.SharpWaste.Charging

def horizontalCost (F : TransverseFlow (TransportDirection.horizontal.sectionVelocity
    (speed t L δ)) s) (W μ : ℝ) (Q : ↥I → WindowProfile) (a b : ℝ) :=
  ∑ i, W * ((highVar F W μ Q (Icc a b) i).toReal / 2 + 2 * ((Q i).floor / (Q i).M))

theorem ends_order (ha : a ∈ Icc 0 L) (out : ∀ j, OuterEnd t L (ends j) j) :
    ends false ≤ a ∧ a ≤ ends true := by
  have h : ends false ∈ Icc (-10 : ℝ) (-5) := (out false).range
  have k : ends true ∈ Icc (L + 5) (L + 10) := (out true).range
  exact ⟨by linarith [ha.1, h.2], by linarith [ha.2, k.1]⟩

theorem charge_sum (pw : 0 < W) (fits : OnGrid F r W Q)
    (lo : ends false ≤ a) (hi : a ≤ ends true)
    (fin : ∀ i, highVar F W μ Q (Icc (ends false) (ends true)) i ≠ ⊤) :
    ENNReal.ofReal (highCharge F W μ Q (uIcc a (ends false))) +
      ENNReal.ofReal (highCharge F W μ Q (uIcc a (ends true))) =
      ENNReal.ofReal (horizontalCost F W μ Q (ends false) (ends true)) := by
  have pos (U) : 0 ≤ highCharge F W μ Q U :=
    Finset.sum_nonneg fun i _ => mul_nonneg pw.le (price_nn fits i)
  rw [← ENNReal.ofReal_add (pos _) (pos _), uIcc_of_ge lo, uIcc_of_le hi]
  apply congrArg ENNReal.ofReal
  unfold highCharge horizontalCost
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have eq : highVar F W μ Q (Icc (ends false) a) i + highVar F W μ Q (Icc a (ends true)) i =
      highVar F W μ Q (Icc (ends false) (ends true)) i := by
    simpa only [highVar, univ_inter] using eVariationOn.Icc_add_Icc
      (fun v => cut μ ((Q i).clipped F (edge W i) v)) lo hi (mem_univ _)
  obtain ⟨l, r⟩ := ENNReal.add_lt_top.mp (eq.trans_lt (fin i).lt_top)
  unfold highPrice
  rw [← eq, ENNReal.toReal_add l.ne r.ne]
  ring

theorem side_sum (m : Measure Point) (lo : ends false ≤ a) (hi : a ≤ ends true) :
    m (sideRegion a (ends false)) + m (sideRegion a (ends true)) ≤ m univ := by
  have dis : Disjoint (sideRegion a (ends false)) (sideRegion a (ends true)) := by
    unfold sideRegion
    rw [min_eq_right lo, max_eq_left lo, min_eq_left hi, max_eq_right hi]
    exact disjoint_left.mpr fun _ h k => h.2.not_ge k.1.le
  rw [← measure_union dis (zone_measurable _ measurableSet_Ioo)]
  exact measure_mono (subset_univ _)

theorem comparison_add {C d β μ H K ρ p Z δ T η σ B θ : ℝ}
    {size lines joint approx area flux l r u v h n : ℝ≥0∞}
    (hi : l + r = h) (short : u + v ≤ n) :
    comparisonCost C d β μ H K ρ p Z δ T η σ B θ size lines joint approx area flux l u +
      comparisonCost C d β μ H K ρ p Z δ T η σ B θ size lines joint approx area flux r v ≤
    2 * comparisonCost C d β μ H K ρ p Z δ T η σ B θ size lines joint approx area flux 0 0 +
      ENNReal.ofReal (C / d) * (ENNReal.ofReal (1 + H) * h) +
      ENNReal.ofReal (d / 8 + β / 2) *
        (ENNReal.ofReal (1 + 4 * H) * (ENNReal.ofReal p * n) / 2) := by
  rw [← hi]
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_right (ENNReal.div_le_div_right
    (mul_le_mul_right (mul_le_mul_right short _) _) _) _))
  unfold comparisonCost spanCost jumpPrice returnPrice
  simp only [ENNReal.div_eq_inv_mul]
  exact le_of_eq (by ring)

end SquarePacking.SquareCovering.Sharp
