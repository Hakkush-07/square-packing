module

public import SquarePacking.WastedSpace.SharpWaste.Spans.CappedSections
public import SquarePacking.WastedSpace.SharpWaste.TiltBudget
public import SquarePacking.WastedSpace.SharpWaste.SignedLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Selecting lines from plane integrals

A nonnegative continuous density with a finite plane integral yields
a uniform integral bound on every line outside a set of small width.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging Filter

theorem width_markov {g : ℝ → ℝ≥0∞} (mg : Measurable g) {B H : ℝ}
    (ph : 0 < H) (bound : (∫⁻ y, g y) ≤ ENNReal.ofReal (B * H)) :
    ∃ X : Set ℝ, MeasurableSet X ∧ volume X ≤ ENNReal.ofReal B ∧
      ∀ y ∉ X, g y ≤ ENNReal.ofReal H := by
  let X := {y | ENNReal.ofReal H ≤ g y}
  have mx : MeasurableSet X := measurableSet_le measurable_const mg
  refine ⟨X,mx,?_,fun y hy => le_of_not_ge hy⟩
  have a : ENNReal.ofReal H * volume X ≤ ENNReal.ofReal (B * H) := by
    rw [← setLIntegral_const]
    exact (setLIntegral_mono' (g := g) mx (fun _ h => h)).trans
      ((setLIntegral_le_lintegral _ _).trans bound)
  rw [mul_comm B, ENNReal.ofReal_mul ph.le] at a
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ph).ne'
    ENNReal.ofReal_ne_top).mp a

theorem line_cuts {g : Point → ℝ} (cg : Continuous g) (ng : ∀ z, 0 ≤ g z)
    (ig : Integrable g) {B H : ℝ} (ph : 0 < H) (total : (∫ z, g z) ≤ B * H)
    (d : TransportDirection) :
    ∃ X : Set ℝ, MeasurableSet X ∧ volume X ≤ ENNReal.ofReal B ∧
      ∀ y ∉ X, Integrable (fun t => g (d.physical (y,t))) ∧
        (∫ t, g (d.physical (y,t))) ≤ H ∧
        (∫⁻ t, ENNReal.ofReal (g (d.physical (y,t)))) ≤ ENNReal.ofReal H := by
  have m := cg.measurable.ennreal_ofReal
  have h : (∫⁻ y, lineMass d (fun z => ENNReal.ofReal (g z)) y) ≤
      ENNReal.ofReal (B * H) := by
    rw [lintegral_lineMass d m,← ofReal_integral_eq_lintegral_ofReal ig (ae_of_all _ ng)]
    exact ENNReal.ofReal_le_ofReal total
  obtain ⟨X,mx,bx,cost⟩ := width_markov (measurable_lineMass d m) ph h
  refine ⟨X,mx,bx,?_⟩
  intro y hy
  have nn := ae_of_all (volume : Measure ℝ) fun t => ng (d.physical (y,t))
  have ci := cg.comp (d.physical.continuous.comp
    ((continuous_const (y := y)).prodMk continuous_id'))
  have it : Integrable (fun t => g (d.physical (y,t))) :=
    ⟨ci.aestronglyMeasurable,by
      unfold HasFiniteIntegral
      simp_rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (ng _)]
      exact lt_of_le_of_lt (cost y hy) ENNReal.ofReal_lt_top⟩
  refine ⟨it,?_,cost y hy⟩
  rw [← ENNReal.ofReal_le_ofReal_iff ph.le,ofReal_integral_eq_lintegral_ofReal it nn]
  exact cost y hy

variable {n : ℕ} {L δ : ℝ} {P : Packing (Fin n) L L}

theorem cap_outside (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (d : TransportDirection) {t : ℝ} (out : t ≤ -1 ∨ L + 1 ≤ t) (y : ℝ) :
    capField P.pinwheelCompletion δ (d.physical (y,t)) = 0 := by
  rcases out with a | b
  · exact (empty_entry P hl hp hs d a y).1
  rw [← Quarter.cap P,← Quarter.cap (Quarter.packing P)]
  have eq : boardTurn L (boardTurn L (d.physical (y,t))) = d.physical (L-y,L-t) := by
    cases d <;> rfl
  rw [eq]
  exact (empty_entry _ hl hp hs d (by linarith) _).1

end SquarePacking.WastedSpace.SharpWaste.Spans
