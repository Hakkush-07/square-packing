module

public import SquarePacking.WastedSpace.Chords.Moment
public import SquarePacking.WastedSpace.Orientations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An obstruction from the second inclination

If the packing is sufficiently full compared to the separation b, its
least tilt is small. Combining the centre estimate with the Fourier
bound controls θ²L² by E/b. A long chord then forces the signed
fractional-part obstruction.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Chords

/-- A minimum absolute inclination is controlled by the square root
of the mean angular energy. The area assumption supplies the tile count. -/
theorem smallest_angle :
    ∃ A > (0 : ℝ), ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L) {θ : ℝ},
      1 ≤ L → P.waste ≤ L / 2 → (∀ i, |θ| ≤ (P.tile i).inclination) →
      |θ| * L ≤ A * P.waste := by
  obtain ⟨C,hC,energy⟩ := exists_realPacking_angularEnergy_bound.{0}
  refine ⟨Real.sqrt (2*C),by positivity,?_⟩
  intro L n P θ hL small least
  have lp := zero_le_one.trans hL
  have he := P.waste_nonneg lp lp
  have lower : (Fintype.card (Fin n) : ℝ) * |θ| ^ 2 ≤ P.angularEnergy := by
    simpa [Packing.angularEnergy] using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => pow_le_pow_left₀ (abs_nonneg θ) (least i) 2)
  have count : L ^ 2 ≤ 2 * (Fintype.card (Fin n) : ℝ) := by
    unfold Packing.waste at small
    nlinarith
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [lower,energy _ P lp lp,mul_le_mul_of_nonneg_right count (sq_nonneg |θ|)]

/-- There is no constant term in the energy estimate. For waste below
one, use the quadratic bound from the minimum-angle lemma instead. -/
theorem separated_energy :
    ∃ d > (0 : ℝ), ∃ B > (0 : ℝ), ∀ {L : ℝ} {n : ℕ}
      (P : Packing (Fin n) L L) {θ b : ℝ}, 1 ≤ L → 0 < b → b ≤ 1 →
      (∀ i, |θ| ≤ (P.tile i).inclination) → separated P θ b → P.waste ≤ d * b * L →
      θ ^ 2 * L ^ 2 ≤ B * (P.waste / b) ∧
      ∀ v : ℝ, 0 < v → v ≤ 1 / 1024 → P.waste ≤ d * v * L →
        ∃ m : ℕ, L - v < (m : ℝ) * Real.cos θ ∧ (m : ℝ) * Real.cos θ ≤ L := by
  obtain ⟨A,hA,minimal⟩ := smallest_angle
  obtain ⟨D,hD,centres⟩ := centre_control
  obtain ⟨K,hK,bound⟩ := exists_wave_bound
  let d := min (1 / 2) (min (1 / (1024 * A)) (D / 1024))
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,A^2+16*(1+K),by positivity,?_⟩
  intro L n P θ b hL hb hb' least sep small
  have lp := zero_lt_one.trans_le hL
  have he := P.waste_nonneg lp.le lp.le
  have short : P.waste ≤ d * L := small.trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hd.le hb') lp.le)
  have d1 : d ≤ 1 / 2 := min_le_left ..
  have d2 : d ≤ 1 / (1024 * A) := (min_le_right ..).trans (min_le_left ..)
  have d3 : d ≤ D / 1024 := (min_le_right ..).trans (min_le_right ..)
  have base := minimal P hL (show P.waste ≤ L / 2 by
    linarith [mul_le_mul_of_nonneg_right d1 lp.le]) least
  have low : |θ| ≤ b / 1024 := by
    apply le_of_mul_le_mul_right _ lp
    have hdA := (le_div_iff₀ (by positivity : 0 < 1024*A)).mp d2
    linarith only [base,mul_le_mul_of_nonneg_left small hA.le,
      mul_le_mul_of_nonneg_right hdA (mul_pos hb lp).le]
  have hθ : |θ| ≤ 1 / 1024 := by linarith
  have chosen := centres P hL hb (by norm_num : (0 : ℝ) < 1 / 1024) le_rfl hθ sep
    (small.trans (by gcongr; linarith)) (short.trans (by gcongr; linarith))
  refine ⟨?_,fun v hv hv' full =>
    (centres P hL hb hv hv' hθ sep (small.trans (by gcongr; linarith))
      (full.trans (by gcongr; linarith))).1⟩
  have cost : P.waste ≤ P.waste / b := (le_div_iff₀ hb).mpr
    (mul_le_of_le_one_right he hb')
  have nn := he.trans cost
  by_cases tiny : P.waste ≤ 1
  · have aux := pow_le_pow_left₀ (by positivity) base 2
    rw [mul_pow,sq_abs,mul_pow] at aux
    have sq : P.waste ^ 2 ≤ P.waste / b := (pow_le_of_le_one he tiny (by decide : 2 ≠ 0)).trans cost
    exact aux.trans (mul_le_mul (by linarith) sq (sq_nonneg _) (by positivity))
  obtain ⟨s,many,good⟩ := chosen.2
  have h := (moment_lower P lp.le hb hθ (by linarith) sep s many good).trans
    (bound P hL hb hb' (by linarith [small_cos hθ]) (Real.cos_le_one _))
  linarith only [h, cost, le_of_not_ge tiny, mul_nonneg (sq_nonneg A) nn]


/-- Rounding a chord *up* forces a secant excess. -/
theorem round_up {k m : ℕ} {L r θ : ℝ} (h : L = k + r)
    (hl : 1 ≤ L) (hr : 0 ≤ r)
    (hit : (k : ℝ) < m * Real.cos θ) (fit : (m : ℝ) * Real.cos θ ≤ L) :
    (1-r) * L ≤ θ ^ 2 * L ^ 2 := by
  have lp := zero_le_one.trans hl
  by_cases big : 1 ≤ θ ^ 2
  · have a : 1-r ≤ θ ^ 2 * L := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right a lp]
  have mp := Nat.cast_nonneg (α := ℝ) m
  have kk : (k : ℝ) < m := hit.trans_le (mul_le_of_le_one_right mp (Real.cos_le_one _))
  have up : (k : ℝ) + 1 ≤ m := by
    exact_mod_cast Nat.succ_le_of_lt (show k < m by exact_mod_cast kk)
  have cos := Real.one_sub_sq_div_two_le_cos (x := θ)
  have ml : (m : ℝ) ≤ 2 * L := by
    linarith [mul_le_mul_of_nonneg_left (show 1 / 2 ≤ Real.cos θ by linarith) mp]
  have dist : 1-r ≤ θ ^ 2 * L := by
    linarith only [h,up,fit,mul_le_mul_of_nonneg_left cos mp,
      mul_le_mul_of_nonneg_right ml (sq_nonneg θ)]
  linarith only [mul_le_mul_of_nonneg_right dist lp]

/-- The sign-sensitive chord bound. If all tiles are parallel, b can
be set to one. Otherwise b may be the second smallest inclination,
counting different signed orientations separately. -/
theorem chord_bound :
    ∃ c > (0 : ℝ), ∀ {L : ℝ} {k n : ℕ} (P : Packing (Fin n) L L) {r θ b : ℝ},
      1 ≤ L → L = k + r → 0 ≤ r → r ≤ 1 → 0 < b → b ≤ 1 →
      (∀ i, |θ| ≤ (P.tile i).inclination) → separated P θ b →
      c * L * min r (b * (1-r)) ≤ P.waste := by
  obtain ⟨d,hd,B,hB,energy⟩ := separated_energy
  let c := min (d / 1024) (1 / B)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  intro L k n P r θ b hl eq hr hr' hb hb' least sep
  have lp := zero_lt_one.trans_le hl
  have e := P.waste_nonneg lp.le lp.le
  have cd : c ≤ d / 1024 := min_le_left ..
  have cb := (le_div_iff₀ hB).mp (show c ≤ 1 / B from min_le_right ..)
  by_contra! bad
  have rr := bad.trans_le (mul_le_mul_of_nonneg_left (min_le_left ..) (mul_pos hc lp).le)
  have bb := bad.trans_le (mul_le_mul_of_nonneg_left (min_le_right ..) (mul_pos hc lp).le)
  have rp : 0 < r := pos_of_mul_pos_right (e.trans_lt rr) (mul_pos hc lp).le
  have small : P.waste ≤ d * b * L := by
    linarith only [bb, mul_le_mul_of_nonneg_right (show c ≤ d by linarith) (mul_pos hb lp).le,
      mul_nonneg (mul_pos hc lp).le (mul_nonneg hb.le hr)]
  obtain ⟨bound,row⟩ := energy P hl hb hb' least sep small
  let v := min r (1 / 1024)
  have v0 : 0 < v := lt_min rp (by norm_num)
  have cv : c * r ≤ d * v := by
    unfold v
    rcases le_total r (1 / 1024) with lo|hi
    · rw [min_eq_left lo]
      exact mul_le_mul_of_nonneg_right (by linarith) hr
    · rw [min_eq_right hi]
      linarith [mul_le_of_le_one_right hc.le hr']
  obtain ⟨m,hit,fit⟩ := row v v0 (min_le_right ..)
    (by linarith only [rr,mul_le_mul_of_nonneg_right cv lp.le])
  have dist := round_up eq hl hr (show (k : ℝ) < m * Real.cos θ by
    linarith [show v ≤ r from min_le_left ..]) fit
  have cost : (1-r) * L * b ≤ B * P.waste := by
    have z := dist.trans bound
    rw [← mul_div_assoc] at z
    exact (le_div_iff₀ hb).mp z
  linarith only [bb,mul_le_mul_of_nonneg_left cost hc.le,mul_le_mul_of_nonneg_right cb e]

end SquarePacking.WastedSpace.Chords
