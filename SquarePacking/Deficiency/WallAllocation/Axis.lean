module

public import SquarePacking.Deficiency.WallAllocation.Bands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charge two opposite half-planes together

The transverse measure is restricted at its starting point.
A full time span of one axis and two disjoint label sets suffice. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallAllocation

open WastedSpace.SharpWaste

open Spans Charging PhysicalWindows

variable {ι : Type} {tile : ι → UnitSquare} {δ W ν μ y x t E h : ℝ} {I : Finset ℤ}
    (Q : ↥I → Tube tile δ) (R : ↥I → Work)

def remainder (W μ y t h E : ℝ) (q : Point → ℝ≥0∞) (S : Set ℝ) :=
  2 * (WallPeaks.high Q R W μ y t S / ENNReal.ofReal E) +
    (2 * ∫⁻ p in Icc y t ×ˢ S, q p) / ENNReal.ofReal (h * E)

private theorem transverse (q : Point → ℝ≥0∞) {S : Set ℝ} (ms : MeasurableSet S) (y t : ℝ) :
    (∫⁻ p in Icc y t ×ˢ S, q p) + (∫⁻ p in Icc y t ×ˢ Sᶜ, q p) ≤ ∫⁻ p, q p := by
  have disj : Disjoint (Icc y t ×ˢ S) (Icc y t ×ˢ Sᶜ) := by
    exact disjoint_left.mpr fun _ a b => b.2 a.2
  rw [← lintegral_union (measurableSet_Icc.prod ms.compl) disj]
  exact setLIntegral_le_lintegral _ _

private theorem charge {a b c d u v i j long f : ℝ≥0∞}
    (sum : a + b + (c + d) + (u + v) ≤ long) (sub : i + j ≤ f)
    (ph : 0 < h) (pe : 0 < E) :
    2 * (a / ENNReal.ofReal E) + 2 * (b / ENNReal.ofReal E) +
      2 * (c / ENNReal.ofReal E) + 2 * (d / ENNReal.ofReal E) +
      (2 * (u / ENNReal.ofReal E) + (2 * i) / ENNReal.ofReal (h * E)) +
      (2 * (v / ENNReal.ofReal E) + (2 * j) / ENNReal.ofReal (h * E)) ≤
    2 * (long + f / ENNReal.ofReal h) / ENNReal.ofReal E := by
  refine le_trans ?_ (ENNReal.div_le_div_right (mul_le_mul_right
    (add_le_add sum (ENNReal.div_le_div_right sub _)) _) _)
  simp only [div_eq_mul_inv]
  rw [ENNReal.ofReal_mul ph.le, ENNReal.mul_inv
    (.inl (ENNReal.ofReal_pos.mpr ph).ne') (.inr (ENNReal.ofReal_pos.mpr pe).ne')]
  exact le_of_eq (by ring)

theorem axis_cost (pos : ∀ i, 0 < (Q i).M) (zero : ∀ i, (Q i).slope = 0)
    (span : ∀ i, Icc y t ⊆ Icc (R i).first (R i).last) (yx : y ≤ x) (xt : x ≤ t)
    (W ν μ : ℝ) (ph : 0 < h) (pe : 0 < E) (q : Point → ℝ≥0∞)
    {S : Set ℝ} (ms : MeasurableSet S) :
    2 * (low Q R W ν y t S / ENNReal.ofReal E) +
    2 * (low Q R W ν y t Sᶜ / ENNReal.ofReal E) +
    2 * (middle Q R W ν μ y x / ENNReal.ofReal E) +
    2 * (middle Q R W ν μ x t / ENNReal.ofReal E) +
    remainder Q R W μ y t h E q S + remainder Q R W μ y t h E q Sᶜ ≤
    2 * (longitudinal Q R W ν μ + (∫⁻ p, q p) / ENNReal.ofReal h) / ENNReal.ofReal E := by
  apply charge _ (transverse q ms y t) ph pe
  obtain ⟨lo, hi⟩ := split_labels Q R (W := W) (ν := ν) (μ := μ) (y := y) (t := t) ms
  rw [lo, middle_add Q R yx xt, hi]
  exact long_cost Q R pos zero span W ν μ

end SquarePacking.Deficiency.WallAllocation
