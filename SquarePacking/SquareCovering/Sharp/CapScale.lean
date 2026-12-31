module

public import SquarePacking.SquareCovering.Sharp.Oscillation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rescaling a saturated cap on one smoothing disk -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste


variable {n : ℕ} {t : Fin n → UnitSquare} {L δ : ℝ} {f : Point → ℝ}
  {p : Point} {i : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))}

private theorem scale_signed {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (q : UnitSquare)
    (ia : a ≤ q.inclination) (ib : b ≤ q.inclination) :
    b * signedCap a q = a * signedCap b q := by
  unfold signedCap
  split
  · rw [← q.abs_signedAngle] at ia ib
    rcases le_total 0 q.signedAngle with h | h
    · rw [abs_of_nonneg h] at ia ib
      rw [min_eq_right ia, min_eq_right ib, max_eq_right (by linarith : -a ≤ a),
        max_eq_right (by linarith : -b ≤ b), mul_comm]
    · rw [abs_of_nonpos h] at ia ib
      rw [min_eq_left (h.trans ha.le), min_eq_left (h.trans hb.le),
        max_eq_left (by linarith : q.signedAngle ≤ -a),
        max_eq_left (by linarith : q.signedAngle ≤ -b)]
      ring
  · ring

private theorem scale_cross (a b : ℝ) (q : UnitSquare) :
    b * crossCap a q = a * crossCap b q := by
  unfold crossCap
  split <;> ring

theorem scale_average {a b : UnitSquare → ℝ} {A B : ℝ}
    (eq : ∀ x ∈ disk p (1 / 200), A * raw t L a x = B * raw t L b x) :
    A * average t L a p = B * average t L b p := by
  rw [average_eq, average_eq, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    dsimp only
    rw [mul_left_comm A, mul_left_comm B]
    by_cases h : angleKernel (p - x) = 0
    · simp [h]
    rw [eq x (angleKernel_support p h)]

theorem scale_vector {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (le : a ≤ b)
    (all : ∀ x ∈ disk p (1 / 200), b ≤ (representative t L x).inclination) :
    b * ‖vector t L a p‖ = a * ‖vector t L b p‖ := by
  have eq : b • vector t L a p = a • vector t L b p := by
    apply Complex.ext
    · simp only [Complex.smul_re, smul_eq_mul]
      exact scale_average (A := b) (B := a) (a := signedCap a) (b := signedCap b)
        (t := t) (L := L) (p := p) fun x hx =>
          scale_signed ha hb _ (le.trans (all x hx)) (all x hx)
    · simp only [Complex.smul_im, smul_eq_mul]
      exact scale_average (A := b) (B := a) (a := crossCap a) (b := crossCap b)
        (t := t) (L := L) (p := p) fun x _ => scale_cross a b _
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb] using congrArg norm eq

/-- If the cap is active and a nearby tile has a large inclination, either
the local cost already pays for half that inclination, or the entire disk
is saturated at half the inclination. In the second case change the cap
height before applying the absolute approximation bound. -/
theorem large_inclination (c : Covers t (rect L L)) (hl : 0 ≤ L) (h : Control t L f)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (near : (disk p 4 ∩ (complete t L i).closedTile).Nonempty)
    (active : ‖vector t L δ p‖ ≤ δ / 4)
    (big : δ / 2 ≤ (complete t L i).inclination) :
    (complete t L i).inclination ≤ 144 * f p := by
  let q := complete t L i
  let b := q.inclination / 2
  have hb : 0 < b := by unfold b q; linarith only [hp, big]
  have hs' : b ≤ Real.pi / 8 := by unfold b; linarith only [q.inclination_le]
  change δ / 2 ≤ q.inclination at big
  change q.inclination ≤ _
  have nn := h.nonneg p
  rcases le_total b δ with le | le
  · have e := (abs_le.mp (magnitude_error c hl h hp hs near)).1
    have lo := le_min big (by linarith : δ / 2 ≤ δ)
    unfold b at le
    unfold q at *
    linarith only [le, lo, active, e]
  by_cases paid : b ≤ f p
  · unfold b at paid
    linarith only [paid, nn]
  have all (x) (hx : x ∈ disk p (1 / 200)) : b ≤ (representative t L x).inclination := by
    have e := (abs_le.mp ((abs_inclination_sub_le _ _).trans
      (close_owner c hl h near (small_disk hx)))).1
    unfold b q at *
    linarith only [e, paid]
  have low : ‖vector t L b p‖ ≤ b / 4 := by
    apply le_of_mul_le_mul_left _ hp
    rw [← scale_vector hp hb le all]
    linarith only [mul_le_mul_of_nonneg_left active hb.le]
  have e := (abs_le.mp (magnitude_error c hl h hb hs' near)).1
  rw [min_eq_right (show b ≤ (complete t L i).inclination by unfold b q; linarith [big])] at e
  unfold b q at *
  linarith only [low, e, nn]

end SquarePacking.SquareCovering.Sharp
