module

public import SquarePacking.SquareCovering.Sharp.SmoothMoments
public import SquarePacking.SquareCovering.Sharp.ColumnRatio
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! # From the travel budget to uniform vertical flatness on straight columns -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s r H R S B : ℝ}
  {d : TransportDirection} {v : Point → ℝ} {F : TransverseFlow v s} {D : ℝ → ℝ}
variable {e α Q : ℝ}

def straightLoss (E Q S B H : ℝ) :=
  windowLoss (transportFactor * E) S B H + Q / (S / 4) + 2 * S

theorem straight_flat (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hk : 0 ≤ K) (h : Control t L (fun p => K * density t L 12 p))
    (he : 0 < e) (ph : 0 < H) (hh : H ≤ 1 / 16) (ps : 0 < S) (pb : 0 < B)
    (room : S / 2 + 100 / e + B ≤ S)
    (iw : Integrable (fun p => |speed t L (1 / 4) p|))
    (cost : (∫ p, |speed t L (1 / 4) p|) ≤ Q)
    (small : e ^ 2 * (flatError (sourceFactor K) (100 / e) H B +
      2 * ((diskArea 12).toReal * (n - L ^ 2 : ℝ))) ≤ α * 10 ^ 2) :
    ∃ U : Set ℝ, MeasurableSet U ∧
      volume U ≤ ENNReal.ofReal (straightLoss (n - L ^ 2 : ℝ) Q S B H) ∧
      ∀ x ∈ Icc 0 L, x ∉ U → ∀ y ∈ Icc 0 L, verticalFlat (complete t L) e α (x, y) := by
  have cv : Continuous (fun p => |speed t L (1 / 4) p|) :=
    (average_regular t L (abs_slopeWeight_le (by norm_num : (0 : ℝ) < 1 / 4))).continuous.abs
  have vel (p) : |TransportDirection.vertical.sectionVelocity (speed t L (1 / 4)) p| ≤
      |speed t L (1 / 4) p| := (abs_neg _).le
  obtain ⟨U, mu, size, good⟩ := straight_sections c hl opt hk h ph hh ps (by positivity)
    pb room .vertical cv iw vel
  refine ⟨U, mu, size.trans (ENNReal.ofReal_le_ofReal (add_le_add (add_le_add le_rfl
    (div_le_div_of_nonneg_right cost (by positivity))) le_rfl)), ?_⟩
  intro x hx out y hy
  obtain ⟨b, bound⟩ := good x hx out y hy
  obtain ⟨idn, mass⟩ := density_integral c hl 12
  refine ⟨b, le_trans (mul_le_mul_of_nonneg_left bound (sq_nonneg e)) ?_⟩
  apply le_trans _ small
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg e)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (setIntegral_le_integral idn (ae_of_all _ fun _ => ENNReal.toReal_nonneg)).trans_eq mass

theorem speed_cost :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L b W : ℝ},
      Covers t (rect L L) → 0 ≤ L → n = number ⊤ L →
      (n - L ^ 2 : ℝ) ≤ W → 0 < b → 1 ≤ W * b →
      Integrable (fun p => |speed t L (1 / 4) p|) ∧
        (∫ p, |speed t L (1 / 4) p|) ≤ 5 * L ^ 2 * b ^ 2 + C * (W ^ 2 / b + W) := by
  obtain ⟨C, pc, bounds⟩ := smooth_moments
  refine ⟨C, pc, ?_⟩
  intro n t L b W c hl opt ew pb large
  obtain ⟨_, iv, m, _⟩ := bounds c hl opt (by norm_num : (0 : ℝ) < 1 / 4)
    (by linarith [Real.pi_gt_three]) ew pb large
  exact ⟨iv, (le_add_of_nonneg_left (integral_nonneg fun _ => norm_nonneg _)).trans m⟩

end SquarePacking.SquareCovering.Sharp
