module

public import SquarePacking.HypercubePacking.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Separated planar marks

The open disks of radius r around marks at mutual distance at least 2r
are disjoint, even in the equality case. They fit in the square expanded
by r in each direction.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric

namespace SquarePacking.Piercing.Planar

open HypercubePacking

/-- The disk area bound for any nonnegative radius. -/
theorem separated_area {L r : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r)
    (S : Finset (Point 2)) (hs : ∀ p ∈ S, p ∈ container 2 L)
    (sep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (2 * r) ^ 2 ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) :
    (S.card : ℝ) * (Real.pi * r ^ 2) ≤ (L + 2 * r) ^ 2 := by
  let disk (p : Point 2) := ball (WithLp.toLp 2 p : Euclidean 2) r
  let box : Set (Point 2) := Set.Icc (fun _ => -r) (fun _ => L + r)
  have apart : (S : Set (Point 2)).PairwiseDisjoint disk := by
    intro p hp q hq ne
    apply ball_disjoint_ball
    rw [← two_mul]
    apply (sq_le_sq₀ (by positivity) dist_nonneg).mp
    rw [dist_eq_norm_sub, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    exact sep p hp q hq ne
  have incl : (⋃ p ∈ S, disk p) ⊆ (WithLp.ofLp : Euclidean 2 → Point 2) ⁻¹' box := by
    intro x hx
    obtain ⟨p, hp, hit⟩ := Set.mem_iUnion₂.mp hx
    have h : ‖x - WithLp.toLp 2 p‖ < r := by rwa [← dist_eq_norm_sub]
    have bound (i) : |x.ofLp i - p i| < r :=
      (PiLp.norm_apply_le (x - WithLp.toLp 2 p) i).trans_lt h
    constructor
    · intro i
      have lo : 0 ≤ p i := (hs p hp).1 i
      change -r ≤ x.ofLp i
      linarith only [lo, (abs_lt.mp (bound i)).1]
    · intro i
      have hi : p i ≤ L := (hs p hp).2 i
      change x.ofLp i ≤ L + r
      linarith only [hi, (abs_lt.mp (bound i)).2]
  have area : volume box = ENNReal.ofReal (L + 2 * r) ^ 2 := by
    simp [box, Real.volume_Icc_pi, show L + r - -r = L + 2 * r by ring]
  have cmp := measure_mono (μ := volume) incl
  rw [measure_biUnion_finset apart (fun _ _ => measurableSet_ball),
    (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (measurableSet_Icc.nullMeasurableSet (μ := volume)), area] at cmp
  simp only [disk, EuclideanSpace.volume_ball_fin_two, Finset.sum_const, nsmul_eq_mul] at cmp
  have hreal := ENNReal.toReal_mono (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne cmp
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ L + 2 * r), mul_comm Real.pi] using hreal

theorem separated_card {L : ℝ} (hL : 0 ≤ L) (S : Finset (Point 2))
    (hs : ∀ p ∈ S, p ∈ container 2 L)
    (sep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (1.14 : ℝ) ^ 2 ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) :
    (S.card : ℝ) * (Real.pi * 0.57 ^ 2) ≤ (L + 1.14) ^ 2 := by
  have e : (2 : ℝ) * 0.57 = 1.14 := by norm_num
  rw [← e]
  exact separated_area hL (by norm_num) S hs (by rwa [e])

end SquarePacking.Piercing.Planar
