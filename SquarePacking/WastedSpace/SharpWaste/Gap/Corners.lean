module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cancellation of the four boundary pieces in the high frame
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Fourier

theorem moment_partition {ι : Type*} (S : Finset ι) (q : ι → Set Point)
    (Q : Set Point) (cq : IsCompact Q)
    (mq : ∀ i ∈ S, MeasurableSet (q i)) (sub : ∀ i ∈ S, q i ⊆ Q)
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (q i) (q j)) :
    moment Q = moment (Q \ ⋃ i ∈ S, q i) + ∑ i ∈ S, moment (q i) := by
  have ig : IntegrableOn (planeMode 1 1) Q :=
    (continuous_planeMode 1 1).continuousOn.integrableOn_compact cq
  have m := S.measurableSet_biUnion mq
  simp only [moment, setIntegral_sdiff m ig (iUnion₂_subset sub),
    integral_biUnion_finset S mq dis (fun i hi => ig.mono_set (sub i hi)), ← Finset.mul_sum]
  ring

/-- Horizontal characters are taken at the left of each row, vertical
ones at the bottom of each column. Primes denote the opposite ends. -/
def corners (x y j k A A' C C' B B' D D' : ℂ) :=
  (x - A) * (j - B) - (y - A') * (j - D) -
    (x - C) * (k - B') + (y - C') * (k - D')

theorem four_corners (x y j k A C B D : ℂ) :
    corners x y j k A A C C B B D D - (y - x) * (k - j) =
      (C - A) * (D - B) := by
  unfold corners
  ring

private theorem edge {x y : ℂ} (a : ‖x‖ = 1) (b : ‖y‖ = 1) : ‖x - y‖ ≤ 2 :=
  (norm_sub_le x y).trans (by rw [a,b]; norm_num)

theorem edge_error (x y j k A A' C C' B B' D D' : ℂ)
    (xx : ‖x‖ = 1) (yy : ‖y‖ = 1) (jj : ‖j‖ = 1) (kk : ‖k‖ = 1)
    (cc : ‖C‖ = 1) (dd : ‖D‖ = 1) (ff : ‖D'‖ = 1) :
    ‖corners x y j k A A C C B B D D - corners x y j k A A' C C' B B' D D'‖ ≤
      2 * (‖A' - A‖ + ‖C' - C‖ + ‖B' - B‖ + ‖D' - D‖) := by
  have eq : corners x y j k A A C C B B D D - corners x y j k A A' C C' B B' D D' =
      (j - D) * (A - A') + (x - C) * (B - B') +
      (k - D') * (C' - C) + (y - C) * (D' - D) := by
    unfold corners
    ring
  have h {u : ℂ} (v : ℂ) (hu : ‖u‖ ≤ 2) : ‖u * v‖ ≤ 2 * ‖v‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg v)
  rw [eq]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (h _ (edge jj dd)) (h _ (edge xx cc))))
      (h _ (edge kk ff)))) (h _ (edge yy cc))).trans ?_)
  rw [norm_sub_rev A A',norm_sub_rev B B']
  linarith

/-- Clean-edge estimate. The decomposition records the four corner
pieces and all fully contained low tiles. Other pieces have a full chord.
The sum of the four edge errors has not been absorbed into the area bill. -/
theorem corner_bound {ι : Type*} (S : Finset ι) (q : ι → UnitSquare)
    {t : ℝ} (low : ∀ i ∈ S, |(q i).angle| ≤ t)
    {U : Set Point} (fin : volume U ≠ ⊤)
    {a b j k : ℝ} (ab : a ≤ b) (jk : j ≤ k)
    (A A' C C' B B' D D' : ℂ) (cc : ‖C‖ = 1) (dd : ‖D‖ = 1) (ff : ‖D'‖ = 1)
    (split : moment (Icc a b ×ˢ Icc j k) = moment U + (∑ i ∈ S, moment (q i).openTile) +
      corners (gridPhase a) (gridPhase b) (gridPhase j) (gridPhase k) A A' C C' B B' D D') :
    ‖C - A‖ * ‖D - B‖ ≤
      2 * (‖A' - A‖ + ‖C' - C‖ + ‖B' - B‖ + ‖D' - D‖) +
        (2 * Real.pi) ^ 2 * ((volume U).toReal + 64 * t ^ 2 * S.card) := by
  rw [moment_box ab jk] at split
  rw [← norm_mul,← four_corners (gridPhase a) (gridPhase b) (gridPhase j) (gridPhase k),
    split,add_comm (moment U + _),← sub_sub,mul_add ((2 * Real.pi) ^ 2)]
  exact (norm_sub_le _ _).trans (add_le_add (edge_error _ _ _ _ _ _ _ _ _ _ _ _
    (norm_gridPhase _) (norm_gridPhase _) (norm_gridPhase _) (norm_gridPhase _) cc dd ff)
    ((norm_add_le _ _).trans (add_le_add (moment_waste fin) (moment_low S q low))))

end SquarePacking.WastedSpace.SharpWaste.Gap
