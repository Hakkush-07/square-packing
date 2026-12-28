module

public import SquarePacking.WastedSpace.SharpWaste.Gap.RunWidths
public import SquarePacking.WastedSpace.SharpWaste.Gap.MaterialExchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Signed material exchange and the raw width increment -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans
open scoped Interval

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}
variable {L cut τ C a b : ℝ} {A B : Snapshot L cut τ}

theorem exchange_eq (h : TransversePair F G) (A B : Snapshot L cut τ) (a b : ℝ)
    (side : Bool) :
    gainMass F G A B a b side + leafMass F G a (A.run side) =
      dropMass F G A B a b side + ∫⁻ y in B.labels F G b side, leafJac F G a y := by
  have eq (U V : Set ℝ) (mu : MeasurableSet U) :
      (∫⁻ y in V \ U, leafJac F G a y) + (∫⁻ y in U, leafJac F G a y) =
      ∫⁻ y in V ∪ U, leafJac F G a y := by
    rw [← lintegral_union mu disjoint_sdiff_left,sdiff_union_self]
  exact (eq _ _ (A.labels_measurable h a side)).trans (by
    rw [union_comm]
    exact (eq _ _ (B.labels_measurable h b side)).symm)

def widthSlack (τ H V : ℝ) := τ + V ^ 2 * (H + 2 * τ)

theorem match_mass {H V : ℝ} {D : Bool → ℝ} (h : TransversePair F G)
    (speed : ∀ z, |w z| ≤ V) (nt : 0 ≤ τ) (wide : ∀ j, D j ∈ Ioc τ (τ + H))
    (ok : WidthMatch A D) (a : ℝ) (side : Bool) :
    leafMass F G a (A.run side) ≠ ∞ ∧
    |(leafMass F G a (A.run side)).toReal - D side| ≤ widthSlack τ H V := by
  have nd : 0 ≤ D side := nt.trans (wide side).1.le
  have nh : 0 ≤ H := by linarith [(wide side).1,(wide side).2]
  obtain ⟨lo,hi⟩ := h.mass_bounds a (A.interval side).measurableSet speed
  have upper := hi.trans (mul_le_mul_right (ok side).1 _)
  rw [← ENNReal.ofReal_add nd nt,← ENNReal.ofReal_mul (by positivity)] at upper
  have ne := ne_top_of_le_ne_top ENNReal.ofReal_ne_top upper
  have lower := (ok side).2.trans (add_le_add lo le_rfl)
  have lb := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ne,ENNReal.ofReal_ne_top⟩) lower
  have ub := ENNReal.toReal_mono ENNReal.ofReal_ne_top upper
  rw [ENNReal.toReal_ofReal nd,ENNReal.toReal_add ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal nt] at lb
  rw [ENNReal.toReal_ofReal (by positivity)] at ub
  refine ⟨ne,abs_le.mpr ⟨?_,?_⟩⟩ <;> unfold widthSlack
  · linarith [show 0 ≤ V ^ 2 * (H + 2 * τ) by positivity]
  linarith [mul_le_mul_of_nonneg_left (wide side).2 (sq_nonneg V)]

/-- Gains and withdrawals use the initial section of each transition.
Only the transported second interval needs a Jacobian correction. -/
theorem signed_exchange {H V : ℝ} {D E : Bool → ℝ} (h : TransversePair F G)
    (speed : ∀ z, |w z| ≤ V) (nt : 0 ≤ τ) (wa : ∀ j, D j ∈ Ioc τ (τ + H))
    (wb : ∀ j, E j ∈ Ioc τ (τ + H)) (ma : WidthMatch A D) (mb : WidthMatch B E)
    (a b : ℝ) (side : Bool) (fin : (∫⁻ y, leafFlux F G a b y) ≠ ∞) :
    let g := gainMass F G A B a b side
    let d := dropMass F G A B a b side
    g ≠ ∞ ∧ d ≠ ∞ ∧ |g.toReal - d.toReal - (E side - D side)| ≤
      2 * widthSlack τ H V + (∫⁻ y, leafFlux F G a b y).toReal := by
  intro g d
  obtain ⟨fa,pa⟩ := match_mass h speed nt wa ma a side
  obtain ⟨fb,pb⟩ := match_mass h speed nt wb mb b side
  let U := B.labels F G b side
  let m := ∫⁻ y in U, leafJac F G a y
  let e := ∫⁻ y, leafFlux F G a b y
  have hi : m ≤ leafMass F G b (B.run side) + e := h.transport_cost a b U
  have lo : leafMass F G b (B.run side) ≤ m + e := by
    have eq : leafFlux F G b a = leafFlux F G a b := by
      funext y
      rw [leafFlux,leafFlux,stepFlux,stepFlux,uIoc_comm]
    have le := h.transport_cost b a U
    rw [eq] at le
    exact le
  have fm := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨fb,fin⟩) hi
  have fg : g ≠ ∞ := ne_top_of_le_ne_top fm (lintegral_mono_set sdiff_subset)
  have fd : d ≠ ∞ := ne_top_of_le_ne_top fa (lintegral_mono_set sdiff_subset)
  have bal : g + leafMass F G a (A.run side) = d + m := exchange_eq h A B a b side
  have eq := congrArg ENNReal.toReal bal
  have ub := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fb,fin⟩) hi
  have lb := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fm,fin⟩) lo
  rw [ENNReal.toReal_add fg fa,ENNReal.toReal_add fd fm] at eq
  rw [ENNReal.toReal_add fb fin] at ub
  rw [ENNReal.toReal_add fm fin] at lb
  refine ⟨fg,fd,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [eq,lb,ub,abs_le.mp pa,abs_le.mp pb]

end SquarePacking.WastedSpace.SharpWaste.Gap
