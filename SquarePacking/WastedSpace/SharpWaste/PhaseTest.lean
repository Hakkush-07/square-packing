module

public import SquarePacking.WastedSpace.SharpWaste.DiagonalWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Stability of the two-phase test

The two factors are individually bounded by two. Keeping the dependence
on their errors separate allows both profile substitution and comparison
at the same point of an actual and a parallel tile.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {R e : ℝ} {a b : ℝ → ℂ} {F G F' G' : ℂ}

private theorem phase_diff_one (hF : ‖F‖ ≤ 1) (x : ℝ) : ‖F - gridPhase x‖ ≤ 2 := by
  exact (norm_sub_le ..).trans (by rw [norm_gridPhase]; linarith)

theorem phaseTest_le (ha : DiagonalTest R e a) (hb : DiagonalTest R e b)
    (p : Point) (hF : ‖F‖ ≤ 1) (hG : ‖G‖ ≤ 1) : ‖phaseTest a b p F G‖ ≤ 4 * e ^ 2 := by
  have he := (norm_nonneg _).trans (ha.bound 0)
  rw [phaseTest, norm_mul, norm_mul, norm_mul]
  exact (mul_le_mul (mul_le_mul (ha.bound _) (phase_diff_one hF _) (norm_nonneg _) he)
    (mul_le_mul (hb.bound _) (phase_diff_one hG _) (norm_nonneg _) he)
    (by positivity) (by positivity)).trans_eq (by ring)

theorem phaseTest_diff (ha : DiagonalTest R e a) (hb : DiagonalTest R e b)
    (p : Point) (hF : ‖F'‖ ≤ 1) (hG : ‖G‖ ≤ 1) :
    ‖phaseTest a b p F G - phaseTest a b p F' G'‖ ≤
      2 * e ^ 2 * (‖F - F'‖ + ‖G - G'‖) := by
  have he := (norm_nonneg _).trans (ha.bound 0)
  have eq : phaseTest a b p F G - phaseTest a b p F' G' =
      (a p.1 * b p.2) * ((F - F') * (G - gridPhase p.2) +
        (F' - gridPhase p.1) * (G - G')) := by unfold phaseTest; ring
  rw [eq, norm_mul, norm_mul]
  have est : ‖(F - F') * (G - gridPhase p.2) + (F' - gridPhase p.1) * (G - G')‖ ≤
      ‖F - F'‖ * 2 + 2 * ‖G - G'‖ := (norm_add_le ((F - F') * (G - gridPhase p.2))
    ((F' - gridPhase p.1) * (G - G'))).trans (by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (phase_diff_one hG _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (phase_diff_one hF _) (norm_nonneg _)))
  exact (mul_le_mul (mul_le_mul (ha.bound _) (hb.bound _) (norm_nonneg _) he)
    est (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem integrableOn_phaseTest (ha : DiagonalTest R e a) (hb : DiagonalTest R e b)
    {F G : Point → ℂ} (mf : Measurable F) (mg : Measurable G)
    (hf : ∀ p, ‖F p‖ ≤ 1) (hg : ∀ p, ‖G p‖ ≤ 1)
    {s : Set Point} (fin : volume s ≠ ⊤) :
    IntegrableOn (fun p => phaseTest a b p (F p) (G p)) s := by
  have m := continuous_gridPhase.measurable
  have hm : Measurable (fun p => phaseTest a b p (F p) (G p)) :=
    ((ha.measurable.comp measurable_fst).mul (mf.sub (m.comp measurable_fst))).mul
      ((hb.measurable.comp measurable_snd).mul (mg.sub (m.comp measurable_snd)))
  exact (integrableOn_const (C := 4 * e ^ 2) fin).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun p => phaseTest_le ha hb p (hf p) (hg p))

theorem phaseTest_outside (ha : DiagonalTest R e a) (hb : DiagonalTest R e b)
    {p : Point} (hp : p ∉ box 0 R) (F G : ℂ) : phaseTest a b p F G = 0 := by
  rw [centered_box, mem_prod, not_and_or] at hp
  rcases hp with hp | hp
  · simp [phaseTest, ha.outside _ hp]
  · simp [phaseTest, hb.outside _ hp]

end SquarePacking.WastedSpace.SharpWaste
