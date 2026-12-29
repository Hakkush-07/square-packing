module

public import SquarePacking.Deficiency.ColumnPitch.Oscillation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Constructing the slope data of the band -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.ColumnPitch

open StripCover

variable {n k : ℕ} {P : Packing (Fin n) k k} {l u B δ C : ℝ} {col : Fin n → ℕ}
  {b : ℕ → ℝ}

theorem slope_angle {q : UnitSquare} (small : q.inclination ≤ 1 / 16) :
    |slope q - q.signedAngle| ≤ q.inclination ^ 2 := by
  have t := Real.le_tan q.inclination_nonneg
    (q.inclination_le.trans_lt (by linarith [Real.pi_pos]))
  have h := abs_le.mp (slope_error small)
  have w := abs_le.mp (sin_le q)
  rw [← q.abs_signedAngle] at t w
  unfold StripCover.slope at h ⊢
  rcases le_total 0 q.signedAngle with pos | neg
  · rw [abs_of_nonneg pos] at t w
    rw [abs_of_nonneg (sub_nonneg.mpr t)]
    linarith only [h.2, w.2]
  rw [abs_of_nonpos neg] at t w
  rw [Real.tan_neg] at t
  rw [abs_of_nonpos (by linarith only [t] : Real.tan q.signedAngle - q.signedAngle ≤ 0)]
  linarith only [h.1, w.1]

namespace Aligned

variable (D : Aligned P l u B col) (lines : OnLines P l u δ C)
  (low : B ≤ δ / 2) (peak : Peaks P l u col b) (pos : 0 < C)

def band : Band P where
  l := l
  u := u
  bottom := D.bottom
  top := D.top
  col := col
  index := D.index
  m := B
  nm := D.nn
  small := D.small
  B := B
  nB := D.nn
  τ j := |b j|
  b := b
  d j := 4 * C * load P l u j + |b j| ^ 2
  cap := fun _ hj => D.cap peak hj
  nb := fun j _ => by linarith [abs_nonneg (b j)]
  nd := fun j _ => add_nonneg (mul_nonneg (by positivity) (load_nn P l u j)) (sq_nonneg _)
  center := fun _ hj i hi => (le_add_of_nonneg_right (P.tile i).inclination_nonneg).trans
    (D.individual hj hi)
  angle := fun j _ => peak.cap j
  near := by
    intro j hj i hi
    have a := peak.cap j i hi
    have sm := (a.trans (D.cap peak hj)).trans D.small
    rcases peak.witness j with ⟨_, h⟩ | ⟨r, hr, eq⟩
    · rw [h] at hi
      exact (Finset.notMem_empty i hi).elim
    apply (abs_sub_le _ (P.tile i).signedAngle _).trans
    have bd := D.oscillation lines low hj hi hr
    rw [← eq] at bd
    rw [add_comm (4 * C * _)]
    exact add_le_add ((slope_angle sm).trans
      (pow_le_pow_left₀ (P.tile i).inclination_nonneg a 2)) bd
  sum := D.sum

end Aligned

namespace Band

variable (D : Band P)

def energy := ∑ j ∈ Finset.range k, D.τ j ^ 2

def variation := ∑ j ∈ Finset.range k, D.d j

def total := ∑ j ∈ Finset.range k, D.τ j

theorem total_nn : 0 ≤ D.total :=
  Finset.sum_nonneg fun _ h => (D.column (Finset.mem_range.mp h)).nn

theorem total_sq : D.total ^ 2 ≤ k * D.energy := by
  simpa [total, energy] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k)
    (fun _ => (1 : ℝ)) D.τ

end Band

theorem Aligned.variation_bound (D : Aligned P l u B col) (lines : OnLines P l u δ C)
    (low : B ≤ δ / 2) (peak : Peaks P l u col b) (pos : 0 < C) :
    let H := D.band lines low peak pos
    H.variation ≤ 4 * C * density P l u + H.energy := by
  intro H
  change (∑ j ∈ Finset.range k, (4 * C * load P l u j + |b j| ^ 2)) ≤ _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (load_sum P l u) (by positivity)) le_rfl

end SquarePacking.Deficiency.ColumnPitch
