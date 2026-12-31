module

public import SquarePacking.SquareCovering.Sharp.OwnerTilt
public import SquarePacking.SquareCovering.Sharp.BandScale
public import SquarePacking.SquareCovering.Sharp.RatioBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! # Incompatibility of the transported flatness tests at a tilted center -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s r H R S B : ℝ}
  {d : TransportDirection} {v : Point → ℝ} {F : TransverseFlow v s} {D : ℝ → ℝ}

variable {k τ : ℝ} {z : Point}

theorem flat_at_center (hk : 0 ≤ K) (pk : 0 < k) (ok : bandFlat (sourceFactor K) k ≤ 20)
    (ps : 0 < s) (ss : s ≤ 1) (tol : Tolerance (1 / 4) τ)
    (g : GoodCenter t L K (s ^ 2) (1 / 4) τ z)
    (flat : FlatAt t L d z (bandRadius s)
      (windowCost t L K (bandRadius s) (k * s) (bandBudget k s) z)) :
    ∃ b : ℂ, (s ^ 2) ^ 2 * (∫ p in box z (10 * 10 / s ^ 2), ‖character t L d p - b‖) ≤
      1 / 4 * 10 ^ 2 := by
  obtain ⟨b, bound⟩ := flat
  rw [show (10 : ℝ) * 10 = 100 by norm_num]
  refine ⟨b, (mul_le_mul_of_nonneg_left bound (by positivity)).trans ?_⟩
  have s₂ : s ^ 2 ≤ 1 := pow_le_one₀ ps.le ss
  have sub : bandRadius s + 1 ≤ 1000 / s ^ 2 := by unfold bandRadius; field_simp; linarith
  have low := (boxError_bounds t L z hk sub).2.trans (g.low.trans tol.low)
  have sm := mul_le_of_le_one_left
    (integral_nonneg (μ := volume.restrict (box z (bandRadius s + 1)))
      (fun p => show 0 ≤ density t L 12 p from ENNReal.toReal_nonneg))
    (pow_le_one₀ (sq_nonneg s) s₂ (n := 2))
  unfold windowCost
  linarith only [band_flat pk ok ps ss, sm, low, Real.pi_le_four]

theorem band_obstruction (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hk : 0 ≤ K) (h : Control t L (fun p => K * density t L 12 p))
    (pk : 0 < k) (ok : bandFlat (sourceFactor K) k ≤ 20)
    (ps : 0 < s) (ss : s ≤ 1 / 16) (tol : Tolerance (1 / 4) τ)
    (g : GoodCenter t L K (s ^ 2) (1 / 4) τ z)
    (tilt : ownerTilt t L z ∈ Icc (s ^ 2) (4 * s ^ 2))
    (flat : ∀ d, FlatAt t L d z (bandRadius s)
      (windowCost t L K (bandRadius s) (k * s) (bandBudget k s) z)) : False := by
  obtain ⟨j, hj, eq⟩ := owner_hit c hl z
  rw [← eq] at tilt
  have ss' : s ≤ 1 := by linarith
  have e := sq_pos_of_pos ps
  have sm : (complete t L j).inclination ≤ Real.pi / 16 := by
    nlinarith [tilt.2, Real.pi_gt_three]
  have step := g.near j hj sm
  have freq := (reference_sine_band (by norm_num : (0 : ℝ) < 1 / 4) e (T := 4) _
    (by linarith [tilt.1]) (by linarith [tilt.2]) sm step).1
  have low := g.low
  rw [← show (100 : ℝ) * 10 = 1000 by norm_num] at low
  have m := local_inputs c hl opt hk h (le_refl 10) e (pow_le_one₀ ps.le ss')
    (low.trans tol.low) hj sm
  have nn := boxError_nonneg t L hk z (100 * 10 / s ^ 2)
  obtain ⟨a, ha⟩ := flat_at_center hk pk ok ps ss' tol g (flat .horizontal)
  obtain ⟨b, hb⟩ := flat_at_center hk pk ok ps ss' tol g (flat .vertical)
  exact (tol.product _ nn low).not_ge (m.two_flat le_rfl e (by norm_num) le_rfl
    (tol.variation _ nn low) freq a b ha hb)

end SquarePacking.SquareCovering.Sharp
