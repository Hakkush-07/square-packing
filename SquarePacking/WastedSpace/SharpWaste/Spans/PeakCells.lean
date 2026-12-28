module

public import SquarePacking.WastedSpace.SharpWaste.Spans.EndCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The peak cost on each half of a sampled line

The variation is taken on the closed span. Its contribution is
counted once per nominal cell width. The additive threshold is
kept separate so that it is paid only on the surviving heights.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging Joint

def peakVariation {ι : Type} {tile : ι → UnitSquare} {δ : ℝ} (Q : Tube tile δ) (R : Work)
    (μ l r : ℝ) := eVariationOn (fun t => cut μ (Q.clipped R t)) (Icc l r)

def peakAdd {ι : Type} {tile : ι → UnitSquare} {δ : ℝ} (Q : Tube tile δ) (R : Work)
    (μ l r : ℝ) := (peakVariation Q R μ l r).toReal / 2 + Q.floor / Q.M

theorem peak_add_nonneg {ι : Type} {tile : ι → UnitSquare} {δ : ℝ} {Q : Tube tile δ}
    (data : Q.Basic) (R : Work) (μ l r : ℝ) : 0 ≤ peakAdd Q R μ l r :=
  add_nonneg (div_nonneg ENNReal.toReal_nonneg (by norm_num))
    (div_nonneg data.floor data.weight.pos.le)

theorem peak_add {ι : Type} {tile : ι → UnitSquare} {δ l r μ t : ℝ}
    {Q : Tube tile δ} {R : Work} (ht : t ∈ Icc l r)
    (a : Q.clipped R l ≤ μ) (b : Q.clipped R r ≤ μ)
    (fin : peakVariation Q R μ l r ≠ ∞) :
    uncut Q R t ≤ μ + peakAdd Q R μ l r := by
  have lim := peak_on_span ht a b
  have v := (ENNReal.toReal_mono fin lim)
  rw [ENNReal.toReal_ofReal'] at v
  have k := (le_max_left _ _).trans v
  unfold uncut peakAdd
  linarith only [k]

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    (f : ∀ j, Family P (axis j) s r δ W M e α β U N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) (μ l u : ℝ)

theorem grid_peak :
    (∑ i : ↥(f j).grid, ENNReal.ofReal W *
      peakVariation ((f j).large i) (R ⟨j,.inl i⟩) μ l u) ≤
      peakOn (windows f) R (long f) W μ (across (axis j)) l u := by
  rw [peakOn,across_twice]
  apply grid_cost f j
  intro i
  rw [ite_eq_left (show long f ⟨j,.inl i⟩ = true from rfl)]
  rfl

theorem peak_total (hl : 0 ≤ L) (pw : 0 < W) (sg : γ ≤ 1 / 10) (nf : 0 ≤ ξ)
    (fin : peakOn (windows f) R (long f) W μ (across (axis j)) l u ≠ ∞) :
    (∑ i : ↥(f j).grid, W * peakAdd ((f j).large i) (R ⟨j,.inl i⟩) μ l u) ≤
      (peakOn (windows f) R (long f) W μ (across (axis j)) l u).toReal / 2 +
        2 * ξ * ((diskArea 200).toReal * P.waste) :=
  grid_caps f j hl pw sg nf (grid_peak f R j μ l u) fin

end SquarePacking.WastedSpace.SharpWaste.Spans
