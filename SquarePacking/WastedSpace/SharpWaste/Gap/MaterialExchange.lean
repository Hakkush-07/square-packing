module

public import SquarePacking.WastedSpace.SharpWaste.Gap.SpanErrors
import Mathlib.Tactic.Ring

/-! # Physical gains and withdrawals in initial flux coordinates -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans
open scoped Interval

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}
variable {L cut τ C a b : ℝ} {A B : Snapshot L cut τ}

def gainMass (F : TransverseFlow v s) (G : TransverseFlow w r)
    (A B : Snapshot L cut τ) (a b : ℝ) (side : Bool) :=
  ∫⁻ y in B.labels F G b side \ A.labels F G a side, leafJac F G a y

def dropMass (F : TransverseFlow v s) (G : TransverseFlow w r)
    (A B : Snapshot L cut τ) (a b : ℝ) (side : Bool) :=
  ∫⁻ y in A.labels F G a side \ B.labels F G b side, leafJac F G a y

def sampleWeight (F : TransverseFlow v s) (G : TransverseFlow w r) (a b y : ℝ) :=
  leafJac F G a y - leafFlux F G a b y

namespace TransversePair

variable (h : TransversePair F G)
include h

theorem safe_weight (y a b : ℝ) (t : ℝ) (ht : t ∈ uIcc (leafTime F G a y) (leafTime F G b y)) :
    sampleWeight F G a b y ≤ ENNReal.ofReal (F.jacobian t y) :=
  tsub_le_iff_right.mpr (step_jacobian h.smooth left_mem_uIcc ht)

theorem cost_eq (A B : Snapshot L cut τ) (a b : ℝ) :
    (∑ side, (gainMass F G A B a b side + dropMass F G A B a b side)) =
      ∫⁻ y, leafJac F G a y * leafFlips F G A B a b y := by
  have ma := A.labels_measurable h a
  have mb := B.labels_measurable h b
  simp only [leafFlips,Finset.mul_sum]
  rw [lintegral_finsetSum _ (f := fun j y => leafJac F G a y *
    flipAt (A.labels F G a j) (B.labels F G b j) y) (fun j _ =>
    (h.jac_measurable a).mul (flip_measurable (ma j) (mb j)))]
  apply Finset.sum_congr rfl
  intro j _
  have ind (U : Set ℝ) (y : ℝ) :
      leafJac F G a y * U.indicator (fun _ => (1 : ℝ≥0∞)) y =
      U.indicator (leafJac F G a) y := by
    by_cases m : y ∈ U <;> simp [m]
  simp only [flipAt,mul_add,ind]
  rw [lintegral_add_left ((h.jac_measurable a).indicator ((mb j).diff (ma j))),
    lintegral_indicator ((mb j).diff (ma j)),lintegral_indicator ((ma j).diff (mb j))]
  rfl

theorem cost_measurable (A B : Snapshot L cut τ) (a b : ℝ) :
    Measurable (fun y => leafJac F G a y * leafFlips F G A B a b y) := by
  apply (h.jac_measurable a).mul
  exact Finset.measurable_fun_sum _ fun j _ =>
    flip_measurable (A.labels_measurable h a j) (B.labels_measurable h b j)

theorem charge_flips {Z : Point → ℝ} {d : TransportDirection}
    (ra : A.Reads C (fun x => Z (d.physical (x, G.position x a))))
    (rb : B.Reads C (fun x => Z (d.physical (x, G.position x b)))) (y : ℝ) :
    ENNReal.ofReal C * (leafJac F G a y * leafFlips F G A B a b y) ≤
      sampleWeight F G a b y * materialChange d F Z y (leafTime F G a y) (leafTime F G b y) +
        ENNReal.ofReal C * 2 * stepError F G A B a b y := by
  have le := leaf_flips_le F G A B a b y
  have error {e : ℝ≥0∞} (he : e ≤ stepError F G A B a b y) :
      ENNReal.ofReal C * (e * leafFlips F G A B a b y) ≤
        ENNReal.ofReal C * 2 * stepError F G A B a b y := by
    rw [mul_comm e,← mul_assoc]
    exact mul_le_mul' (mul_le_mul_right le _) he
  by_cases bad : y ∈ exceptions F G A B a b
  · apply le_trans _ le_add_self
    apply error
    rw [stepError,indicator_of_mem bad]
    exact le_self_add
  have pay : ENNReal.ofReal C * leafFlips F G A B a b y ≤
      materialChange d F Z y (leafTime F G a y) (leafTime F G b y) := by
    rw [materialChange,h.along,h.along]
    exact leaf_change ra rb bad
  have le' : leafJac F G a y ≤ sampleWeight F G a b y + leafFlux F G a b y := le_tsub_add ..
  apply (mul_le_mul_right (mul_le_mul_left le' _) _).trans
  rw [add_mul,mul_add,mul_left_comm (ENNReal.ofReal C) (sampleWeight ..)]
  exact add_le_add (mul_le_mul_right pay _) (error le_add_self)

end TransversePair

end SquarePacking.WastedSpace.SharpWaste.Gap
