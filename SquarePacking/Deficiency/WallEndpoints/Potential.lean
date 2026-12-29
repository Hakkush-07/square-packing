module

public import SquarePacking.Deficiency.WallEndpoints.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The full short potential at a fitted endpoint

The error tolerance for the phase fit can be chosen before the cap,
the penalty divisor and the grid. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallEndpoints

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope PhysicalWindows

open Spans

variable {δ U D m e ξ M cap : ℝ} {w : ℝ → ℝ} {d : TransportDirection} {z : Point}

theorem endpoint_bound {ι : Type} {tile : ι → UnitSquare} (pu : 0 < U) (pm : 0 < m)
    (pe : 0 < e) (px : 0 ≤ ξ) (pM : 0 < M) (pc : 0 ≤ cap) :
    endpoint tile δ w U D m ξ (e * U) M cap d z ∈ Icc 0
      (min cap (cut (ξ * e) |weightedMean w D (U * m)
        fun x => sectionAngle tile δ d (z.1 + x, z.2)|)) := by
  have nn : 0 ≤ anchorTilt tile δ d z.1 (z.1 + U) z.2 :=
    integral_nonneg (fun _ => norm_nonneg _)
  rw [PhysicalWindows.endpoint, show m * ξ * (e * U) / (U * m) = ξ * e by field_simp]
  exact potential_bound pc (by positivity) (by positivity) _ _

private theorem lower {x v g t q c p b : ℝ}
    (near : |g - abs t| ≤ 2 * b) (mean : |x - t| ≤ b) (approx : |v - t| ≤ q)
    (floor : 0 ≤ c) (top : g ≤ cap) (penalty : p ≤ M) :
    g - (2 * c + M + (2 * q + 3 * b)) ≤ potential cap c x v p := by
  have mag := (le_abs_self _).trans near
  have comp := (abs_sub_abs_le_abs_sub t v).trans (le_trans (abs_sub_comm t v).le approx)
  have low : g - 2 * b - q ≤ min |v| cap := by
    exact le_min (by linarith) (by linarith [abs_nonneg (v - t), abs_nonneg (x - t)])
  have high : cut c |x - v| ≤ b + q := by
    have h := abs_sub_le x t v
    rw [abs_sub_comm t v] at h
    exact max_le (by linarith) (by linarith [abs_nonneg (x - v)])
  apply le_trans _ (le_max_left _ _)
  linarith only [low, high, penalty]

theorem endpoint_lower {n : ℕ} {L k α B N : ℝ} {P : Packing (Fin n) L L}
    (fit : TraceFit P d δ (3 * U) α e z)
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (pu : 0 < U) (hd : 0 ≤ D) (len : D ≤ U) (pb : 0 < B) (pe : 0 < e)
    (pa : 0 < α) (sa : α ≤ 1 / 4) (mass : 1 / 2 ≤ m)
    (W : Kernel w D (U * m) (B / U) N) (small : 2 * Real.pi * k * e * U ≤ 1)
    (loss : 4 * Real.pi * k ^ 2 * e * U ≤ α)
    (hi : magnitude P.pinwheelCompletion δ d z ≤ k * e)
    (px : 0 ≤ ξ) (pM : 0 < M) (top : magnitude P.pinwheelCompletion δ d z ≤ cap) :
    magnitude P.pinwheelCompletion δ d z -
        (2 * ξ + (k + 1) / M + (2 * fitCost B + 3) * α) * e ≤
      endpoint P.pinwheelCompletion δ w U D m ξ (e * U) M cap d z := by
  have pm : 0 < m := by linarith
  have size : U / 2 ≤ U * m := by nlinarith
  obtain ⟨slope, mean, tilt⟩ := reading_error fit hl hp hs pu hd len pb pe pa size W small loss hi
  have price : anchorTilt P.pinwheelCompletion δ d z.1 (z.1 + U) z.2 / (U * M) ≤
      (k + 1) / M * e := by
    apply (div_le_div_of_nonneg_right tilt (by positivity : 0 ≤ U * M)).trans
    field_simp
    linarith
  have err : |magnitude P.pinwheelCompletion δ d z -
      abs (reading P.pinwheelCompletion δ d z)| ≤ 2 * (α * e) := by
    rw [← mul_assoc]
    exact trace_magnitude fit
  rw [PhysicalWindows.endpoint, show m * ξ * (e * U) / (U * m) = ξ * e by field_simp]
  exact le_trans (by apply le_of_eq; ring)
    (lower err mean slope (mul_nonneg px pe.le) top price)

end SquarePacking.Deficiency.WallEndpoints
