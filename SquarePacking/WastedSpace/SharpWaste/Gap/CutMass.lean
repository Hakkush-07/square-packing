module

public import SquarePacking.WastedSpace.SharpWaste.Gap.CutPosition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Total price of crossing any fixed physical cut -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans
open scoped Interval

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}

def crossingSet (F : TransverseFlow v s) (G : TransverseFlow w r) (x a b : ℝ) :=
  {y | x ∈ uIcc (leafX F G a y) (leafX F G b y)}

namespace TransversePair

variable (h : TransversePair F G)
include h

theorem measurable_crossings (x a b : ℝ) : MeasurableSet (crossingSet F G x a b) := by
  have ma := (h.ordered_x a).monotone.measurable
  have mb := (h.ordered_x b).monotone.measurable
  exact (measurableSet_le (ma.min mb) measurable_const).inter
    (measurableSet_le measurable_const (ma.max mb))

theorem cut_mass (speed : ∀ x t, ENNReal.ofReal |v (x, t)| ≤ lineFlux v t)
    (x a b : ℝ) :
    (∫⁻ y in crossingSet F G x a b, leafJac F G a y) ≤ 8 * cutFlux v G x a b := by
  by_cases inf : cutFlux v G x a b = ∞
  · simp [inf]
  let q := (cutFlux v G x a b).toReal
  let U := Icc (x - 2 * q) (x + 2 * q)
  have sub : crossingSet F G x a b ⊆ leafX F G a ⁻¹' U := by
    intro y hy
    have le := h.cut_reach speed (show x ∈ uIcc (leafX F G a y) (leafX F G b y) from hy)
    have bd : |leafX F G a y - x| ≤ 2 * q := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) inf) le
      simpa only [ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_mul,
        ENNReal.toReal_ofNat] using this
    exact ⟨by linarith [(abs_le.mp bd).1],by linarith [(abs_le.mp bd).2]⟩
  apply (lintegral_mono_set sub).trans
  apply (h.mass_upper a measurableSet_Icc).trans
  rw [Real.volume_Icc,show x + 2 * q - (x - 2 * q) = 4 * q by ring,
    ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_toReal inf,
    ← mul_assoc,show (2 : ℝ≥0∞) * 4 = 8 by norm_num]

/-- A maximal gap and an ordinary transition use the same estimate. -/
theorem crossings (speed : ∀ x t, ENNReal.ofReal |v (x, t)| ≤ lineFlux v t)
    {a b : ℕ → ℝ} {I : Finset ℕ} (ord : SeparatedSteps I a b) (x : ℝ) :
    (∑ i ∈ I, ∫⁻ y in crossingSet F G x (a i) (b i), leafJac F G (a i) y) ≤
      8 * ∫⁻ t, lineFlux v t := by
  apply (Finset.sum_le_sum fun i _ => h.cut_mass speed x (a i) (b i)).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_right (sum_cut_flux v G x ord) _

end TransversePair

end SquarePacking.WastedSpace.SharpWaste.Gap
