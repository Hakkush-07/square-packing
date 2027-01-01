module

public import SquarePacking.Deficiency.Rectangle.Trimming
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A relative estimate for signed travel

Both faces are compared to the same weighted tilt. The coefficient
of the relative term tends to zero even if the sum of the absolute
travel errors grows. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.Rectangle

open WastedSpace.SharpWaste StripFlow ColumnPitch StripCover

namespace Columns

variable {m n a h : ℕ} {Q : Packing (Fin m) n n} {D : Band Q}
  {K s T Z ζ Y : ℝ} {R : D.Room a h (h + h) Y ζ}

def remainder (D : Band Q) (K ζ : ℝ) (L : Layout n (h + h)) (ph : 0 < h) (j : ℕ) :=
  16 * (residual D K ζ j + L.err (tent h ph) j)

/-- One error majorant works for every tile, for both face allowances,
and for the snapped travel. -/
structure Relative (D : Band Q) (L : Layout n (h + h)) (ph : 0 < h)
    (r : ℕ → ℝ) (s U : ℝ) : Prop where
  budget : (∑ j ∈ Finset.range n, r j) ≤ U
  error : ∀ j < n, L.err (tent h ph) j ≤ r j
  mean : ∀ j < n, |tilt L ph j - L.F.b (j + 1)| ≤ r j
  signed : ∀ j < n, ∀ i ∈ D.tiles j, |(Q.tile i).signedAngle - tilt L ph j| ≤ r j
  faces : ∀ j < n, ∀ i, i = j ∨ i = j + 1 →
    L.F.ε i ≤ r j + 60 * s * |tilt L ph j|
  travel : ∀ j < n, |L.F.travel (j + 1) - tilt L ph j| ≤ r j + 360 * s * |tilt L ph j|

private theorem tilt_close (L : Layout n (h + h)) (ph : 0 < h) {j : ℕ} (hj : j < n) :
    |tilt L ph j - L.F.b (j + 1)| ≤ L.err (tent h ph) j := by
  unfold tilt Layout.err
  linarith only [L.near_mean (tent h ph) hj,
    (abs_nonneg _).trans (L.near j hj 0 (Nat.zero_le _))]

private theorem signed_close (S : Selection R) (ph : 0 < h) {j : ℕ} (hj : j < n)
    {i : Fin m} (hi : i ∈ D.tiles j) :
    |(Q.tile i).signedAngle - tilt S.layout ph j| ≤ S.layout.err (tent h ph) j := by
  have low := D.angle j hj i hi
  have eq : S.layout.F.b (j + 1) = D.b j := pad_eq hj D.b
  have fit : |(Q.tile i).signedAngle - S.layout.F.b (j + 1)| ≤ S.layout.d j := by
    rw [eq]
    apply (abs_sub_le _ (slope (Q.tile i)) _).trans
    rw [abs_sub_comm]
    exact (add_le_add ((slope_angle (low.trans ((D.cap _ hj).trans D.small))).trans
      (pow_le_pow_left₀ (Q.tile i).inclination_nonneg low 2)) (D.near _ hj i hi)).trans_eq
      (add_comm ..)
  apply (abs_sub_le _ (S.layout.F.b (j + 1)) _).trans
  rw [abs_sub_comm _ (tilt ..)]
  unfold tilt Layout.err
  linarith only [fit, S.layout.near_mean (tent h ph) hj]

namespace Control

variable (c : Control D K h s T Z) (S : Selection R) (ph : 0 < h)
include c

theorem error_sum :
    (∑ j ∈ Finset.range n, S.layout.err (tent h ph) j) ≤ 4 * Z + 2 * (T / h) := by
  have hp : (0 : ℝ) < h := by exact_mod_cast ph
  have rate : ((h + h : ℕ) : ℝ) * (tent h ph).rate = 2 / (h : ℝ) := by
    change ((h + h : ℕ) : ℝ) * (1 / (h : ℝ) ^ 2) = _
    rw [Nat.cast_add]
    field_simp
    ring
  have eq (j) (hj : j ∈ Finset.range n) :
      S.layout.err (tent h ph) j = 2 * D.tiltError j + (2 / h) * D.τ j := by
    have lt := Finset.mem_range.mp hj
    rw [Layout.err, rate, show S.layout.F.b (j + 1) = D.b j from pad_eq lt D.b, c.mag j lt]
    rfl
  rw [Finset.sum_congr rfl eq, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, D.tilt_sum]
  apply add_le_add (by linarith only [c.variation, c.energy])
  exact (mul_le_mul_of_nonneg_left c.total (by positivity : 0 ≤ 2 / (h : ℝ))).trans_eq (by ring)

private theorem relative_face {j : ℕ} (hj : j < n) {i : ℕ} (hi : i = j ∨ i = j + 1) :
    S.layout.F.ε i ≤ residual D K ζ j + 2 * S.layout.err (tent h ph) j +
      60 * s * |tilt S.layout ph j| := by
  have hit : (D.tiles j).Nonempty := ⟨_, S.mem j hj 0 (Nat.zero_le _)⟩
  apply (c.incident R.positive hj hit hi).trans
  have t : |S.layout.F.b (j + 1)| = D.τ j := by
    rw [show S.layout.F.b (j + 1) = D.b j from pad_eq hj D.b, c.mag _ hj]
  have cmp : D.τ j ≤ |tilt S.layout ph j| + S.layout.err (tent h ph) j := by
    rw [← t]
    have h := tilt_close S.layout ph hj
    rw [abs_sub_comm] at h
    linarith only [(abs_sub_abs_le_abs_sub ..).trans h]
  linarith only [mul_le_mul_of_nonneg_left cmp c.nonneg,
    mul_le_mul_of_nonneg_right c.small (S.layout.err_nn (tent h ph) hj)]

theorem relative :
    Relative D S.layout ph (remainder D K ζ S.layout ph) s
      (16 * (4 * (((n : ℝ) + 1) * ζ + 2 * Z) + (4 * Z + 2 * (T / h)))) := by
  have nn := c.residual_nn R.positive
  have err (j) (hj : j < n) : S.layout.err (tent h ph) j ≤ remainder D K ζ S.layout ph j := by
    unfold remainder
    linarith only [nn j, S.layout.err_nn (tent h ph) hj]
  refine ⟨?_, err, fun j hj => (tilt_close _ _ hj).trans (err j hj),
    fun j hj _ hi => (signed_close S ph hj hi).trans (err j hj), ?_, ?_⟩
  · unfold remainder
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add (c.residual_sum R.positive) (c.error_sum S ph))
      (by norm_num)
  · intro j hj i hi
    unfold remainder
    linarith only [c.relative_face S ph hj hi, nn j, S.layout.err_nn (tent h ph) hj]
  intro j hj
  apply (abs_sub_le _ (S.layout.F.b (j + 1)) _).trans
  rw [Route.travel, add_sub_cancel_left, abs_sub_comm _ (tilt ..)]
  unfold remainder
  linarith only [tilt_close S.layout ph hj, (S.layout.F.step (j + 1)).close,
    c.relative_face S ph hj (Or.inr rfl), nn j, S.layout.err_nn (tent h ph) hj]

end Control
end Columns

end SquarePacking.Deficiency.Rectangle
