module

public import SquarePacking.Finite.Goebel.Variable
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two orientations on either side of every integer -/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel.Bands

open Real WastedSpace WastedSpace.Staircase

private theorem below_stacks {k : ℕ} {r u : ℝ} (hr : 0 < r) (half : r ≤ 1 / 2)
    (hk : 16 ≤ (k : ℝ)) (up : 0 < u) (wide : 3 * u ≤ k) (sq : (k : ℝ) ≤ u ^ 2)
    (cube : (k : ℝ) ^ 2 * r ≤ u ^ 3) :
    ∃ β : ℝ, Fits {0, β} (box (k - r) (k - r))
      (((k : ℝ) - r) ^ 2 - (7 * u + 2 + (3 * u + 2) * u / k)) := by
  have kp : 0 < (k : ℝ) := by linarith
  have big : 4 ≤ u := by nlinarith
  let q := ⌈3 * u / 2⌉₊
  let z := 2 * u / k
  have lo : 3 * u / 2 ≤ q := Nat.le_ceil _
  have hi : (q : ℝ) < 3 * u / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have qp : 0 < (q : ℝ) := by linarith
  have zp : 0 < z := by unfold z; positivity
  have zl : z ≤ 2 / 3 := (div_le_iff₀ kp).mpr (by linarith)
  have kz : (k : ℝ) * z = 2 * u := mul_div_cancel₀ _ kp.ne'
  have test : 2 * (r + z) ≤ q * z ^ 2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos kp)
    have id : (k : ℝ) ^ 2 * z ^ 2 = (2 * u) ^ 2 := by rw [← mul_pow, kz]
    linarith only [cube, mul_le_mul_of_nonneg_left sq up.le, congrArg (fun v : ℝ => q * v) id,
      congrArg (fun v : ℝ => k * v) kz, mul_le_mul_of_nonneg_right lo (sq_nonneg u)]
  have endTest : (q : ℝ) ^ 2 * (1 - z ^ 2) < (q - r - z) ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left test qp.le,
      sq_pos_of_pos (show 0 < r + z by positivity)]
  obtain ⟨c, s, cp, sp, sl, unit, wall⟩ := tilt qp zp (by linarith) (by linarith) endTest
  let a := k - q
  have sub : q ≤ k := by exact_mod_cast (show (q : ℝ) ≤ k by linarith)
  have ca : (a : ℝ) = k - (q : ℝ) := Nat.cast_sub sub
  have cl : c ≤ 1 := by nlinarith
  have width : c + (q : ℝ) * s ≤ a := by
    linarith only [ca, cl, hi, wide, hk, mul_le_mul_of_nonneg_left (sl.le.trans zl) qp.le]
  have height : (q : ℝ) * c + s = k - r - a := by linarith
  refine ⟨arccos c, (square cp sp unit height width).lower ?_⟩
  have loss : (q : ℝ) * s * c ≤ (3 * u + 2) * u / k := by
    have eq : (3 * u + 2) * u / k = (3 * u / 2 + 1) * z := by unfold z; ring
    rw [eq]
    exact (mul_le_of_le_one_right (mul_pos qp sp).le cl).trans
      (mul_le_mul hi.le sl.le sp.le (by positivity))
  linarith only [loss, hi, kz, mul_lt_mul_of_pos_left sl kp, mul_pos hr sp, sq_nonneg s,
    mul_nonneg qp.le (sq_nonneg s)]

/-- Uniform across all integer grids and all positive shortfalls up to 1/2. -/
theorem below_grid_fits {k : ℕ} {r : ℝ} (hk : 1 ≤ k) (hr : 0 < r) (half : r ≤ 1 / 2) :
    ∃ β : ℝ, Fits {0, β} (box (k - r) (k - r))
      (((k : ℝ) - r) ^ 2 - 9 * max (√k) (((k : ℝ) ^ 2 * r) ^ (1 / 3 : ℝ))) := by
  let u := max (√k) (((k : ℝ) ^ 2 * r) ^ (1 / 3 : ℝ))
  have kp : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have up : 0 < u := lt_of_lt_of_le (sqrt_pos_of_pos (by linarith : 0 < (k : ℝ))) (le_max_left ..)
  have sq : (k : ℝ) ≤ u ^ 2 := (sq_sqrt (Nat.cast_nonneg k)).symm.le.trans
    (pow_le_pow_left₀ (sqrt_nonneg _) (le_max_left ..) 2)
  have cube : (k : ℝ) ^ 2 * r ≤ u ^ 3 := by
    have eq : (((k : ℝ) ^ 2 * r) ^ (1 / 3 : ℝ)) ^ 3 = (k : ℝ) ^ 2 * r := by
      simpa using Real.rpow_inv_natCast_pow (by positivity : 0 ≤ (k : ℝ) ^ 2 * r)
        (by decide : (3 : ℕ) ≠ 0)
    exact eq.symm.le.trans (pow_le_pow_left₀ (by positivity) (le_max_right ..) 3)
  by_cases few : 2 * (k : ℝ) ≤ 9 * u
  · have ca : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk]; norm_num
    refine ⟨0, (Fits.grid (by simp) (k - 1) (k - 1)).mono ?_ ?_⟩
    · intro z p
      exact ⟨p.1, by linarith [p.2.1], p.2.2.1, by linarith [p.2.2.2]⟩
    rw [ca]
    change ((k : ℝ) - r) ^ 2 - 9 * u ≤ _
    nlinarith
  have big : 16 ≤ (k : ℝ) := by nlinarith
  have wide : 3 * u ≤ k := by linarith
  obtain ⟨β, fit⟩ := below_stacks hr half big up wide sq cube
  have err : (3 * u + 2) * u / k ≤ 2 * u - 2 := by
    apply (div_le_iff₀ (show (0 : ℝ) < k by linarith)).mpr
    nlinarith [show 4 ≤ u by nlinarith]
  refine ⟨β, fit.lower ?_⟩
  change ((k : ℝ) - r) ^ 2 - 9 * u ≤ _
  linarith

/-- Prescribing exactly the shortfall 1/√k still gives a small loss. -/
theorem prescribed_shortfall {k : ℕ} (hk : 1 ≤ k) :
    let L := (k : ℝ) - 1 / √k
    ∃ β : ℝ, Fits {0, β} (box L L) ((k : ℝ) ^ 2 - (9 * √k + 6)) := by
  intro L
  let u := √k
  have kp : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have up : 0 < u := sqrt_pos_of_pos (by linarith)
  have sq : u ^ 2 = (k : ℝ) := sq_sqrt (by positivity)
  rcases lt_or_ge (k : ℝ) 16 with small | big
  · have ca : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk]; norm_num
    have le : ((k - 1 : ℕ) : ℝ) ≤ L := by
      have x : 1 / u ≤ 1 := (div_le_iff₀ up).mpr (by nlinarith)
      change _ ≤ (k : ℝ) - 1 / u
      linarith
    refine ⟨0, (Fits.grid (by simp) (k - 1) (k - 1)).mono ?_ ?_⟩
    · exact fun _ h => ⟨h.1, h.2.1.trans_le le, h.2.2.1, h.2.2.2.trans_le le⟩
    rw [ca]
    change (k : ℝ) ^ 2 - (9 * u + 6) ≤ _
    nlinarith [show u ≤ 4 by nlinarith]
  have cube : (k : ℝ) ^ 2 * (1 / u) ≤ u ^ 3 := by
    rw [← mul_div_assoc, div_le_iff₀ up, ← sq]
    exact le_of_eq (by ring)
  obtain ⟨β, fit⟩ := below_stacks (by positivity : 0 < 1 / u) ((div_le_iff₀ up).mpr (by nlinarith))
    big up (by nlinarith) sq.symm.le cube
  refine ⟨β, fit.lower ?_⟩
  have eq : (k : ℝ) * (1 / u) = u := by rw [← sq]; field_simp
  have loss : (3 * u + 2) * u / k ≤ 4 := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  change (k : ℝ) ^ 2 - (9 * u + 6) ≤ _
  linarith only [loss, eq, sq_nonneg (1 / u)]

/-- Above an integer, the upright grid or the unscaled band theorem suffices. -/
theorem above_grid_fits {k : ℕ} {r : ℝ} (hk : 1 ≤ k) (hr : 0 ≤ r) (lt : r < 1) :
    ∃ β : ℝ, Fits {0, β} (box (k + r) (k + r))
      (((k : ℝ) + r) ^ 2 - 5 * min (k * r) ((k : ℝ) ^ (2 / 3 : ℝ))) := by
  have kp : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have kp' : 0 < (k : ℝ) := by linarith
  have grid : Fits {0, (0 : ℝ)} (box (k + r) (k + r)) ((k : ℝ) ^ 2) := by
    apply (Fits.grid (by simp) k k).mono
    · rintro z ⟨a, b, c, d⟩
      exact ⟨a, by linarith, c, by linarith⟩
    exact le_of_eq (by ring)
  rcases le_total ((k : ℝ) * r) ((k : ℝ) ^ (2 / 3 : ℝ)) with few | many
  · rw [min_eq_left few]
    exact ⟨0, grid.lower (by nlinarith)⟩
  rw [min_eq_right many]
  let v := (k : ℝ) ^ (1 / 3 : ℝ)
  have vp : 0 < v := by unfold v; positivity
  have cube : v ^ 3 = (k : ℝ) := by
    simpa [v] using rpow_inv_natCast_pow kp'.le (by decide : (3 : ℕ) ≠ 0)
  have sq : (k : ℝ) ^ (2 / 3 : ℝ) = v ^ 2 := by
    unfold v
    rw [← rpow_mul_natCast kp'.le]
    norm_num
  rw [sq]
  let t := (2 * (k : ℝ)) ^ (1 / 3 : ℝ)
  have tp : 0 < t := by unfold t; positivity
  have tc : t ^ 3 = 2 * (k : ℝ) := by
    simpa [t] using rpow_inv_natCast_pow (by positivity : 0 ≤ 2 * (k : ℝ))
      (by decide : (3 : ℕ) ≠ 0)
  have compare : t ^ 2 ≤ 8 / 5 * v ^ 2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity)
    rw [mul_pow, pow_right_comm t, pow_right_comm v, tc, cube]
    nlinarith [sq_nonneg (k : ℝ)]
  rcases le_or_gt t 3 with small | big
  · have lo : 1 ≤ t := by
      by_contra! h
      linarith only [tc, kp, pow_lt_one₀ tp.le h (by decide : (3 : ℕ) ≠ 0)]
    have bound : 2 * (k : ℝ) + 1 ≤ 5 * v ^ 2 := by
      linarith only [tc, compare, mul_nonneg (sub_nonneg.mpr small)
        (show 0 ≤ 8 * t ^ 2 - t - 3 by nlinarith)]
    refine ⟨0, grid.lower ?_⟩
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ (k : ℝ) + r)
      (by linarith : (k : ℝ) + r ≤ k + 1) 2]
  let g := 3 * (1 / t)
  have gp : 0 < g := by unfold g; positivity
  have prod : t * g = 3 := by unfold g; field_simp
  have gl : g ≤ 1 := by nlinarith
  have cost : (2 * k + 2 - g) * g ≤ 5 * v ^ 2 := by
    have est : (2 * k + 2 - g) * g ≤ 25 / 8 * t ^ 2 := by
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos tp)
      have eq : t ^ 2 * ((2 * k + 2 - g) * g) = 3 * t ^ 4 + 6 * t - 9 := by
        rw [← tc]
        linear_combination (t ^ 4 + 2 * t - t * g - 3) * prod
      linarith only [eq, mul_nonneg (sq_nonneg t) (show 0 ≤ t ^ 2 - 9 by nlinarith),
        sq_nonneg (3 * t - 8)]
    linarith
  rcases le_or_gt r g with small | large
  · refine ⟨0, grid.lower ?_⟩
    nlinarith only [cost, mul_nonneg (sub_nonneg.mpr small)
      (show 0 ≤ 2 * (k : ℝ) + g + r by linarith), mul_nonneg gp.le (sub_nonneg.mpr gl)]
  obtain ⟨c, s, _, _, _, _, fit⟩ := common_stacks (mul_one_div_cancel tp.ne') (by positivity)
    (sub_nonneg.mpr large.le) (by change r - g + g < 1; linarith)
  have pack := fit k (by linarith)
  rw [show (k : ℝ) + (r - g) + 3 * (1 / t) = k + r by
    change (k : ℝ) + (r - g) + g = k + r; ring] at pack
  refine ⟨arccos c, pack.lower ?_⟩
  nlinarith only [cost, mul_nonneg gp.le (sub_nonneg.mpr lt.le)]

end SquarePacking.Goebel.Bands
