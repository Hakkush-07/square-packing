module

public import SquarePacking.CubePacking.Asymptotics.ShellBounds
public import SquarePacking.CubePacking.Asymptotics.LocalConservation
import SquarePacking.Geometry.Sqpack
import Sqpack.RyuStairBound

/-! # The cubic upper bound from Ryu's planar staircase

Use the square case of `packsRect_iff` to read Evan Daniel's packing certificate. -/

public section
noncomputable section

open Filter Asymptotics Set MeasureTheory

namespace SquarePacking

/-- A finite packing witness on any side strictly below k gives an upper bound
on the deletion threshold. The witness is also meaningful when its count is zero. -/
private theorem cStar_lt_of_staircase {k c : ℕ} (hk : 0 < k) {s : ℝ} (hsk : s < k)
    (h : UnitSquarePacking.Packs (k ^ 2 - c) s) : cStar k < c := by
  obtain ⟨P⟩ := packs_iff.mp h
  let t := max 0 s
  let P' : Packing (Fin (k ^ 2 - c)) t t :=
    { P with contained := fun i p hp =>
        let h := P.contained i hp
        ⟨⟨h.1.1, h.1.2.trans (le_max_right ..)⟩, ⟨h.2.1, h.2.2.trans (le_max_right ..)⟩⟩ }
  have hfit := P'.card_le_strictPackingNumber (le_max_left ..)
    (max_lt (by exact_mod_cast hk) hsk)
  simp only [Fintype.card_fin] at hfit
  have hcount := packingDeficiency_eq_cStar_add_one hk
  unfold packingDeficiency at hcount
  omega

/-- Ryu's planar two-fifths construction with Evan Daniel's finite packing theorem. -/
theorem cStar_isBigO_two_fifths :
    (fun k : ℕ => (cStar k : ℝ)) =O[atTop] (fun k : ℕ => (k : ℝ) ^ (2 / 5 : ℝ)) := by
  apply IsBigO.of_bound 23
  filter_upwards [eventually_ge_atTop 8000000] with k hk
  have hk₀ : 0 < k := by omega
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk₀
  let B := 20668 / 1000 * (k : ℝ) ^ (2 / 5 : ℝ) + 623 / 1000
  obtain ⟨s, hsk, P⟩ := UnitSquarePacking.Ryu.packs_ryu_thm12 k hk
  have hc := cStar_lt_of_staircase (c := ⌈B⌉₊) hk₀ hsk (by simpa only [sq] using P)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hceil := Nat.ceil_lt_add_one hB
  have hc' : (cStar k : ℝ) < (⌈B⌉₊ : ℕ) := by exact_mod_cast hc
  have hp := Real.one_le_rpow hk₁ (by norm_num : (0 : ℝ) ≤ 2/5)
  change ‖(cStar k : ℝ)‖ ≤ 23 * ‖(k : ℝ) ^ (2/5 : ℝ)‖
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  dsimp only [B] at hceil hc'
  linarith

/-- An unconditional cubic upper bound from the verified planar construction. -/
theorem HypercubePacking.cStar_three_seven_fifths :
    (fun k : ℕ => (HypercubePacking.cStar 3 k : ℝ)) =O[atTop]
      (fun k : ℕ => (k : ℝ) ^ (7 / 5 : ℝ)) :=
  HypercubePacking.cStar_three_seven_fifths_of_planar cStar_isBigO_two_fifths

namespace HypercubePacking

/-- The verified two-fifths planar construction makes the cubic angular first
moment sufficient for divergence of the cubic-to-planar deletion ratio. -/
theorem tendsto_cStar_ratio_of_angular_moment {A : ℝ} (hA : 0 < A) (h : CubicAngularMoment A) :
    Tendsto (fun k : ℕ => (cStar 3 k : ℝ) / (cStar 2 k : ℝ)) atTop atTop := by
  apply tendsto_cStar_ratio_of_bounds (p := 1) (by norm_num : (2 / 5 : ℝ) < 1) _
    cStar_isBigO_two_fifths
  simpa only [Real.rpow_one] using cStar_three_linear_of_angular_moment hA h

/-- For divergence of the ratio it suffices to bound the divergence of one smoothed
angular field. This uses the actual flux, integration by parts, and the planar staircase. -/
theorem tendsto_cStar_ratio_of_smoothed_conservation {A R : ℝ} (hA : 0 < A) (hR : 0 ≤ R)
    {φ : Point 3 → ℝ} (smooth : ContDiff ℝ 1 φ) (compact : HasCompactSupport φ)
    (mass : ∫ x, φ x = 1) (radius : ∀ x ∈ Function.support φ, |x 0| ≤ R)
    (bound : CubicSmoothedConservation φ A) :
    Tendsto (fun k : ℕ => (cStar 3 k : ℝ) / (cStar 2 k : ℝ)) atTop atTop :=
  tendsto_cStar_ratio_of_angular_moment (mul_pos (by linarith : 0 < 1 + R) hA)
    (angularMoment_of_smoothed_divergence hR smooth compact mass radius bound)

/-- The ratio divergence follows from the local test estimate for a single angular
weight, for translates of one compact kernel. -/
theorem tendsto_cStar_ratio_of_local_conservation {φ : Point 3 → ℝ} (smooth : ContDiff ℝ 1 φ)
    (compact : HasCompactSupport φ) (mass : ∫ x, φ x = 1)
    {R : ℝ} (hR : 0 ≤ R) (radius : ∀ x ∈ Function.support φ, |x 0| ≤ R)
    {K : Set (Point 3)} (hK : MeasurableSet K) (hKfin : volume K ≠ ⊤)
    (hvol : 0 < volume.real K) {B : ℝ} (hB : 0 < B)
    (bound : CubicLocalAngularConservation φ K B) :
    Tendsto (fun k : ℕ => (cStar 3 k : ℝ) / (cStar 2 k : ℝ)) atTop atTop :=
  tendsto_cStar_ratio_of_smoothed_conservation (mul_pos hB hvol) hR smooth compact mass radius
    (smoothed_conservation_of_local smooth compact hK hKfin hB.le bound)

/-- The short argument gives a quantitative ratio with exponent 3/5 using only
the local angular estimate and the verified planar staircase. -/
theorem cStar_ratio_three_fifths_of_local_conservation {φ : Point 3 → ℝ}
    (smooth : ContDiff ℝ 1 φ) (compact : HasCompactSupport φ) (mass : ∫ x, φ x = 1)
    {R : ℝ} (hR : 0 ≤ R) (radius : ∀ x ∈ Function.support φ, |x 0| ≤ R)
    {K : Set (Point 3)} (hK : MeasurableSet K) (hKfin : volume K ≠ ⊤)
    (hvol : 0 < volume.real K) {B : ℝ} (hB : 0 < B)
    (bound : CubicLocalAngularConservation φ K B) :
    ∃ b > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      b * (k : ℝ) ^ (3 / 5 : ℝ) ≤ (cStar 3 k : ℝ) / (cStar 2 k : ℝ) := by
  have hm := angularMoment_of_smoothed_divergence hR smooth compact mass radius
    (smoothed_conservation_of_local smooth compact hK hKfin hB.le bound)
  have hl := cStar_three_linear_of_angular_moment
    (mul_pos (by linarith : 0 < 1 + R) (mul_pos hB hvol)) hm
  have h := cStar_ratio_of_bounds (p := 1) (by simpa only [Real.rpow_one] using hl)
    cStar_isBigO_two_fifths
  simpa only [show (1 : ℝ) - 2 / 5 = 3 / 5 by norm_num] using h

end HypercubePacking

end SquarePacking
