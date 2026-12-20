module

public import SquarePacking.WastedSpace.TiltScales.Fourth
public import SquarePacking.WastedSpace.TiltScales.Separated
public import SquarePacking.WastedSpace.TiltScales.Near
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # When three orientations cannot suffice

For large L, combine the two forced populations with
a nearly upright tile. Attaining the tail order at the larger forced
scale then requires a fourth, strictly larger inclination.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace

open TiltScales

/-- A tail of order L^(3/2) above β L^(-1/5) forces order at least
L^(9/10) tiles at scale L^(-1/10), for every fractional part of L. -/
theorem fourth_tilt_population {C c β : ℝ} (hC : 0 < C) (hc : 0 < c) (hβ : 0 < β) :
    ∃ a b d X : ℝ, 0 < a ∧ a < b ∧ 0 < d ∧ 0 < X ∧
      ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      let x := L ^ (1 / 10 : ℝ)
      1 ≤ L → X ≤ x → P.waste ≤ C * x ^ 6 → c * x ^ 15 ≤ P.tiltTail (β / x ^ 2) →
      d * x ^ 9 ≤ P.tiltBand (a / x) (b / x) := by
  let u := Real.sqrt β
  have hu : 0 < u := Real.sqrt_pos.mpr hβ
  obtain ⟨a, b, d, δ, ha, hab, hd, hδ, force⟩ :=
    fourth_tilt_scale hC (mul_pos hc (pow_pos hu 3))
  let X := max (1 / u) (u / Real.sqrt δ)
  refine ⟨a * u, b * u, d / u ^ 3, X, mul_pos ha hu, mul_lt_mul_of_pos_right hab hu,
    by positivity, lt_max_of_lt_left (by positivity), ?_⟩
  intro L n P x hl large waste many
  obtain ⟨broad, small⟩ := max_le_iff.mp large
  have lp := zero_lt_one.trans_le hl
  have xp : 0 < x := by unfold x; positivity
  have eq : L ^ (3 / 5 : ℝ) = x ^ 6 := by
    unfold x
    rw [← Real.rpow_mul_natCast lp.le]
    norm_num
  have rt : Real.sqrt (β / x ^ 2) = u / x := by
    rw [Real.sqrt_div hβ.le, Real.sqrt_sq xp.le]
  have pow : (β / x ^ 2) ^ (3 / 2 : ℝ) = (u / x) ^ 3 := by
    rw [← rt, Real.sqrt_eq_rpow,
      ← Real.rpow_mul_natCast (show 0 ≤ β / x ^ 2 by positivity)]
    norm_num
  have lo : L ^ (-2 / 5 : ℝ) ≤ β / x ^ 2 := by
    have z : L ^ (-2 / 5 : ℝ) = (1 / x ^ 2) ^ 2 := by
      unfold x
      rw [one_div, inv_pow, ← pow_mul, ← Real.rpow_mul_natCast lp.le, ← Real.rpow_neg lp.le]
      norm_num
    rw [z, ← Real.sq_sqrt (show 0 ≤ β / x ^ 2 by positivity), rt]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ (by positivity) xp]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hu).mp broad) xp.le]
  have hi : β / x ^ 2 ≤ δ := by
    rw [← Real.sqrt_le_sqrt_iff hδ.le, rt, div_le_iff₀ xp]
    linarith only [(div_le_iff₀ (Real.sqrt_pos.mpr hδ)).mp small]
  have h := force P hl (by rwa [eq]) lo hi (by
    rw [eq, pow, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right many (pow_pos hu 3).le])
  have pop := h.2
  rw [eq, rt, pow, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)] at pop
  rw [mul_div_assoc, mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [pop]

private theorem fourth_of_bands {C c β a b u v d Y : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hβ : 0 < β) (ha : 0 < a) (hd : 0 < d) :
    ∃ X > (0 : ℝ), ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      let x := L ^ (1 / 10 : ℝ)
      1 ≤ L → X ≤ x → P.waste ≤ C * x ^ 6 → c * x ^ 15 ≤ P.tiltTail (β / x ^ 2) →
      (let y := L ^ (1 / 5 : ℝ)
       Y ≤ y → P.waste ≤ C * y ^ 3 →
       b / y ^ 2 < u / y ∧
         d * y ^ 9 ≤ P.tiltBand (a / y ^ 2) (b / y ^ 2) ∧
         d * y ^ 6 ≤ P.tiltBand (u / y) (v / y)) → ¬ P.UsesAtMost 3 := by
  obtain ⟨B, _, X₁, _, near⟩ := below_first_band hC ha
  obtain ⟨p, q, e, Z, hp, _, he, _, fourth⟩ := fourth_tilt_population hC hc hβ
  let X := max (max 1 (max X₁ Y)) (max Z (v / p))
  refine ⟨X, lt_max_of_lt_left (lt_max_of_lt_left one_pos), ?_⟩
  intro L n P x hl large waste many pair
  obtain ⟨first, last⟩ := max_le_iff.mp large
  obtain ⟨unit, ready⟩ := max_le_iff.mp first
  obtain ⟨endpoints, right⟩ := max_le_iff.mp last
  have lp := zero_lt_one.trans_le hl
  have xp := zero_lt_one.trans_le unit
  have eq : L ^ (1 / 5 : ℝ) = x ^ 2 := by
    unfold x
    rw [← Real.rpow_mul_natCast lp.le]
    norm_num
  have start : max X₁ Y ≤ L ^ (1 / 5 : ℝ) := by
    rw [eq]
    exact ready.trans (le_self_pow₀ unit (by decide))
  have w : P.waste ≤ C * (L ^ (1 / 5 : ℝ)) ^ 3 := by
    rw [eq, ← pow_mul]
    exact waste
  obtain ⟨small,ok⟩ := max_le_iff.mp start
  obtain ⟨i, _, low⟩ := near P hl small w
  have mid := pair ok w
  rw [eq] at mid low
  obtain ⟨sep, lower, upper⟩ := mid
  have high := fourth P hl endpoints waste many
  obtain ⟨j, hj, hj'⟩ := tile_in_band (lt_of_lt_of_le (by positivity) lower)
  obtain ⟨k, hk, hk'⟩ := tile_in_band (lt_of_lt_of_le (by positivity) upper)
  obtain ⟨l, hl', _⟩ := tile_in_band (lt_of_lt_of_le (by positivity) high)
  have gap : v / x ^ 2 ≤ p / x := by
    rw [div_le_div_iff₀ (by positivity) xp]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp right) xp.le]
  intro h
  have ij := low.trans_lt hj
  have jk := (hj'.trans sep.le).trans_lt hk
  have kl := (hk'.trans gap).trans_lt hl'
  rcases split_three_orientations h ij jk l with e | e | e
  · exact (ij.trans (jk.trans kl)).ne' (Chords.same_inclination e)
  · exact (jk.trans kl).ne' (Chords.same_inclination e)
  · exact kl.ne' (Chords.same_inclination e)

/-- Away from integers, a packing attaining the upper order of the
tail at inclination β L^(-1/5) needs at least four orientations. -/
theorem fourth_orientation_required {C c β δ : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ X > (0 : ℝ), ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      let x := L ^ (1 / 10 : ℝ)
      1 ≤ L → X ≤ x → δ ≤ integerDistance L → P.waste ≤ C * x ^ 6 →
      c * x ^ 15 ≤ P.tiltTail (β / x ^ 2) → ¬ P.UsesAtMost 3 := by
  obtain ⟨a,b,u,v,d,Y,ha,_,_,_,hd,_,pair⟩ := simultaneous_tilt_populations hC hδ
  obtain ⟨X,hX,four⟩ := fourth_of_bands (b := b) (u := u) (v := v) (Y := Y) hC hc hβ ha hd
  refine ⟨X,hX,?_⟩
  intro L n P x hl large dist waste many
  exact four P hl large waste many (fun ready => pair P hl ready dist)

/-- The same four orientations are necessary uniformly above an integer
whenever the packing has more tiles than the upright grid. -/
theorem fourth_orientation_above_grid {C c β : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hβ : 0 < β) :
    ∃ X > (0 : ℝ), ∀ {k n : ℕ} {r : ℝ},
      1 ≤ k → k ^ 2 < n → 0 < r → r ≤ 1 / 2 →
      ∀ P : Packing (Fin n) (k + r) (k + r),
      let x := ((k : ℝ) + r) ^ (1 / 10 : ℝ)
      X ≤ x → P.waste ≤ C * x ^ 6 → c * x ^ 15 ≤ P.tiltTail (β / x ^ 2) →
      ¬ P.UsesAtMost 3 := by
  obtain ⟨a,b,u,v,d,Y,ha,_,_,_,hd,_,pair⟩ := uniform_tilt_populations_above_grid hC
  obtain ⟨X,hX,four⟩ := fourth_of_bands (b := b) (u := u) (v := v) (Y := Y) hC hc hβ ha hd
  refine ⟨X,hX,?_⟩
  intro k n r hk hn hr half P x large waste many
  have hl : 1 ≤ (k : ℝ) + r :=
    (show (1:ℝ) ≤ k by exact_mod_cast hk).trans (le_add_of_nonneg_right hr.le)
  exact four P hl large waste many (pair hk hn hr half P)

end SquarePacking.WastedSpace
