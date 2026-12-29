module

public import SquarePacking.Deficiency.ShortSlope.Chords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparison of the mean with the nominal phase

Only the mass ratio D/M matters. On the gaps use the bound two on
the distance to a point of the unit circle. -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.Deficiency.ShortSlope

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {ι : Type} {tile : ι → UnitSquare} {d : TransportDirection}
    {a D t B ρ h p u : ℝ} {i j : ℤ} {f g : ℤ → ι}
    {w : ℝ → ℝ} {M L N R : ℝ} {Z : ℝ → ℂ}

theorem Trace.dist (T : Trace Z) (t z : ℝ) : ‖Z z - gridPhase t‖ ≤ 2 :=
  (norm_sub_le ..).trans (by rw [norm_gridPhase]; linarith [T.bound z])

theorem phase_mean (P : PairRows tile d a D t B ρ h p i j f g)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (tiny : 2 * B ≤ 1 / 64) (hu : |u - a| ≤ 1) (W : Padded w D M L)
    (wide : 1 ≤ D) (ratio : D ≤ R * M) (T : Trace Z) (trace : OnRow tile d g i j u Z) :
    ‖average w M Z - gridPhase t‖ ≤ 48 * R * B := by
  let F := fun z => w z * ‖Z z - gridPhase t‖
  have nn := P.nonneg
  have ig : Integrable F :=
    W.int.mul_bdd (T.meas.sub measurable_const).norm.aestronglyMeasurable
      (ae_of_all _ fun z => (Real.norm_of_nonneg (norm_nonneg _)).trans_le (T.dist t z))
  have supp (z) (hz : z ∉ Icc 10 (D - 10)) : F z = 0 := by
    unfold F
    rw [W.zero _ hz, zero_mul]
  have small (z) : |F z| ≤ ‖Z z - gridPhase t‖ := by
    unfold F
    rw [abs_of_nonneg (mul_nonneg (W.range z).1 (norm_nonneg _))]
    exact mul_le_of_le_one_left (norm_nonneg _) (W.range z).2
  have err (k) (hk : k ∈ Finset.Icc i j) (z) (hz : z ∈ coreChord tile d (g k) u) :
      |F z - 0| ≤ 8 * (tile (g k)).inclination + 8 * B := by
    rw [sub_zero]
    apply (small z).trans
    apply (norm_sub_le_norm_sub_add_norm_sub _ (gridPhase (level tile d (g k) - 1 / 2)) _).trans
    refine add_le_add (trace k hk z hz) ?_
    rw [show level tile d (g k) - 1 / 2 =
      t + (level tile d (g k) - (t + 1 / 2)) by ring]
    exact (phase_distance ..).trans (mul_le_mul_of_nonneg_left (displacement P hk) (by norm_num))
  have cost := quadrature P hd tiny hu (v := fun _ => 0) ig supp
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 8)
    (by positivity : 0 ≤ 8 * B) (fun z => (small z).trans (T.dist t z))
    (by intros; norm_num) err
  simp only [Finset.sum_const_zero, sub_zero] at cost
  apply (T.mean_error W _).trans
  rw [div_le_iff₀ W.pos]
  apply (le_trans (le_abs_self _) cost).trans
  linarith only [mul_le_mul_of_nonneg_right wide nn, mul_le_mul_of_nonneg_right ratio nn]

end SquarePacking.Deficiency.ShortSlope
