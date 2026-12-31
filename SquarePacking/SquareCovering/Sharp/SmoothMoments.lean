module

public import SquarePacking.SquareCovering.Sharp.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The low energy and first moment estimates for the smoothed tilt and speed -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s r H R S B : ℝ}
  {d : TransportDirection} {v : Point → ℝ} {F : TransverseFlow v s} {D : ℝ → ℝ}

theorem vector_compare (c : Covers t (rect L L)) (hl : 0 ≤ L)
    (h : Control t L (fun p => K * density t L 12 p))
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (p : Point) :
    ‖vector t L δ p‖ ≤ ownerTilt t L p + 18 * K * density t L 12 p := by
  obtain ⟨i, hi, eq⟩ := owner_hit c hl p
  have e := (abs_le.mp (magnitude_error c hl h hp hs (incident_near hi))).2
  rw [eq] at e
  linarith only [e, min_le_left (ownerTilt t L p) δ]

theorem smooth_integrals (c : Covers t (rect L L)) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (h : Control t L (fun p => K * density t L 12 p))
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) :
    let G := fun p => ‖vector t L δ p‖
    let D := K * ((diskArea 12).toReal * (n - L ^ 2 : ℝ))
    Integrable G ∧ Integrable (fun p => |speed t L δ p|) ∧
    (∫ p, G p) + (∫ p, |speed t L δ p|) ≤ 5 * (∫ p, ownerTilt t L p) + 202 * D ∧
    ∀ s : ℝ, (∫ p, truncated s G p) ≤
      (∫ p, truncated s (ownerTilt t L) p) + 36 * s ^ 2 * D := by
  intro G D
  have cf : Continuous (speed t L δ) := (average_regular t L (abs_slopeWeight_le hp)).continuous
  have mg : Measurable G := (vector_continuous t L hp hs).norm.measurable
  have i := owner_integrable t hl
  obtain ⟨iw, ew⟩ := density_integral c hl 12
  have nv (p) : 0 ≤ G p := norm_nonneg _
  have cmp := vector_compare c hl h hp hs
  have ig : Integrable G := (i.add (iw.const_mul (18 * K))).mono' mg.aestronglyMeasurable
    (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (nv p)]; exact cmp p)
  have ic := iw.const_mul K
  have step := speed_le c hl h hp hs
  have vel : Integrable (fun p => |speed t L δ p|) :=
    ((ig.const_mul 4).add (ic.const_mul 112)).mono' cf.abs.aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact step p)
  refine ⟨ig, vel, ?_, ?_⟩
  · have a := integral_mono ig (i.add (iw.const_mul _)) cmp
    have b := integral_mono vel ((ig.const_mul _).add (ic.const_mul _)) step
    rw [integral_add' i (iw.const_mul _), integral_const_mul, ew] at a
    rw [integral_add' (ig.const_mul _) (ic.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, ew] at b
    unfold D
    linarith only [a, b]
  intro s
  have it := truncated_integrable (owner_measurable t L) (owner_nonneg t L) i s
  have jt := truncated_integrable mg nv ig s
  have eq : 36 * s ^ 2 * D = ∫ p, (36 * s ^ 2 * K) * density t L 12 p := by
    rw [integral_const_mul, ew]; unfold D; ring
  rw [eq, ← integral_add it (iw.const_mul _)]
  apply integral_mono jt (it.add (iw.const_mul _))
  intro p
  let a := min (G p) (s ^ 2)
  let b := min (ownerTilt t L p) (s ^ 2)
  have na : 0 ≤ a := le_min (nv p) (sq_nonneg _)
  have nb : 0 ≤ b := le_min (owner_nonneg ..) (sq_nonneg _)
  have ub : a + b ≤ 2 * s ^ 2 := by
    simpa [two_mul] using add_le_add (min_le_right (G p) (s ^ 2))
      (min_le_right (ownerTilt t L p) (s ^ 2))
  have nd : 0 ≤ density t L 12 p := ENNReal.toReal_nonneg
  have diff : a - b ≤ 18 * K * density t L 12 p := by
    rw [sub_le_iff_le_add]
    unfold b
    rcases le_total (ownerTilt t L p) (s ^ 2) with le | le
    · rw [min_eq_left le, add_comm]
      exact (min_le_left ..).trans (cmp p)
    rw [min_eq_right le]
    exact (min_le_right ..).trans (le_add_of_nonneg_left (by positivity))
  change a ^ 2 ≤ b ^ 2 + _ * _
  linarith only [mul_le_mul diff ub (add_nonneg na nb) (by positivity)]

/-- Quantitative (2.2). Use a different b for the first moment and for low energy.
Truncation at s² bounds the integral restricted to the set where the tilt is at most s². -/
theorem smooth_moments :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L δ b W : ℝ},
      Covers t (rect L L) → 0 ≤ L → n = number ⊤ L → 0 < δ → δ ≤ Real.pi / 8 →
      (n - L ^ 2 : ℝ) ≤ W → 0 < b → 1 ≤ W * b →
      let G := fun p => ‖vector t L δ p‖
      Integrable G ∧ Integrable (fun p => |speed t L δ p|) ∧
      (∫ p, G p) + (∫ p, |speed t L δ p|) ≤
        5 * L ^ 2 * b ^ 2 + C * (W ^ 2 / b + W) ∧
      ∀ s > 0, (∫ p, truncated s G p) ≤
        L ^ 2 * (2 * b) ^ 4 + C * (W ^ 2 * s + s ^ 2 * W) := by
  obtain ⟨A, pa, owner⟩ := owner_moments
  obtain ⟨K, pk, control⟩ := mass_control
  let D := K * (diskArea 12).toReal
  have nd : 0 ≤ D := mul_nonneg pk.le ENNReal.toReal_nonneg
  refine ⟨5 * A + 202 * D, by positivity, ?_⟩
  intro n t L δ b W c hl opt hp hs ew pb big G
  have nw : 0 ≤ W := le_trans (sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl)) ew
  obtain ⟨first, low⟩ := owner c hl opt ew pb big
  obtain ⟨ig, iv, a, d⟩ := smooth_integrals c hl pk.le (control hl c) hp hs
  have e : K * ((diskArea 12).toReal * (n - L ^ 2 : ℝ)) ≤ D * W := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left ew nd
  refine ⟨ig, iv, a.trans ?_, fun s ps => (d s).trans ?_⟩
  · rw [mul_div_assoc] at first
    linarith only [first, e, mul_nonneg pa.le nw,
      mul_nonneg nd (div_nonneg (sq_nonneg W) pb.le)]
  · linarith only [low s ps, mul_le_mul_of_nonneg_left e (sq_nonneg s),
      show 0 ≤ A * W ^ 2 * s by positivity, show 0 ≤ D * W ^ 2 * s by positivity,
      show 0 ≤ A * s ^ 2 * W by positivity, show 0 ≤ D * s ^ 2 * W by positivity]

end SquarePacking.SquareCovering.Sharp
