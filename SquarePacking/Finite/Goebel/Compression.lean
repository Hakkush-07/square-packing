module

public import SquarePacking.Finite.Goebel.Assembly
public import SquarePacking.Deficiency.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Explicit two-orientation compression

For strict compression choose q = floor(sqrt(2k)) and a shortfall 1/q³.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel.Bands

open Real WastedSpace WastedSpace.Staircase

private theorem small_shortfall {q u : ℝ} (big : 3 ≤ q) (up : 0 < u) (qu : q * u = 1) :
    ∃ c s : ℝ, 0 < c ∧ 0 < s ∧ c ^ 2 + s ^ 2 = 1 ∧ q * c + s = q - u ^ 3 ∧
      1 < q * s ∧ s + u ^ 3 < 2 * u := by
  have ul : u ≤ 1 / 3 := by nlinarith
  let z := 2 * u - u ^ 3
  have zp : 0 < z := by
    unfold z
    linarith only [mul_pos up (show 0 < 2 - u ^ 2 by nlinarith)]
  have qz : q * z = 2 - u ^ 2 := by unfold z; linear_combination (2 - u ^ 2) * qu
  have endTest : q ^ 2 * (1 - z ^ 2) < (q - u ^ 3 - z) ^ 2 := by
    have sq : q ^ 2 * z ^ 2 = (2 - u ^ 2) ^ 2 := by rw [← mul_pow, qz]
    have sub : q - u ^ 3 - z = q - 2 * u := by unfold z; ring
    rw [sub]
    linarith only [sq, qu, pow_pos up 4]
  have short : z < q - u ^ 3 := by unfold z; linarith
  obtain ⟨c, s, cp, sp, sl, unit, height⟩ :=
    tilt (by linarith) zp short (by linarith [pow_pos up 3]) endTest
  refine ⟨c, s, cp, sp, unit, height, ?_, by unfold z at sl; linarith⟩
  apply lt_of_mul_lt_mul_right _ sp.le
  linarith only [mul_pos (show 0 < 1 + c by positivity) (pow_pos up 3),
    mul_pos sp cp, congrArg (fun v => v * (1 + c)) height, congrArg (fun v => q * v) unit]

/-- The chosen q achieves strict compression with a numerical margin in the side. -/
theorem compression_fits {k : ℕ} (hk : 6 ≤ k) :
    let q := ⌊√(2 * (k : ℝ))⌋₊
    let L : ℝ := k - (1 / (q : ℝ)) ^ 3
    0 ≤ L ∧ L < k ∧ ∃ β : ℝ, Fits {0, β} (box L L) ((k : ℝ) ^ 2 - (4 * √(2 * k) + 2)) := by
  intro q L
  let x := √(2 * (k : ℝ))
  have big : 6 ≤ (k : ℝ) := by exact_mod_cast hk
  have sqx : x ^ 2 = 2 * k := sq_sqrt (by positivity)
  have xp : 0 ≤ x := sqrt_nonneg _
  have left : (q : ℝ) ≤ x := Nat.floor_le xp
  have right : x < (q : ℝ) + 1 := Nat.lt_floor_add_one x
  have low : 3 ≤ (q : ℝ) := by
    exact_mod_cast (show 3 ≤ q from Nat.le_floor (show ((3 : ℕ) : ℝ) ≤ x by push_cast; nlinarith))
  have high : (q : ℝ) + 3 ≤ k := by
    by_contra! bad
    have tmp : k < q + 3 := by exact_mod_cast bad
    have ub : (k : ℝ) ≤ q + 2 := by exact_mod_cast (show k ≤ q + 2 by omega)
    have qs : 4 ≤ (q : ℝ) := by linarith
    nlinarith
  let u := 1 / (q : ℝ)
  have qp : (0 : ℝ) < q := by linarith
  have up : 0 < u := by unfold u; positivity
  have qu : (q : ℝ) * u = 1 := mul_one_div_cancel qp.ne'
  obtain ⟨c, s, cp, sp, unit, height, steep, short⟩ := small_shortfall low up qu
  have cl : c ≤ 1 := by nlinarith
  have qs : (q : ℝ) * s < 2 := by
    linarith only [mul_lt_mul_of_pos_left short qp, qu, mul_pos qp (pow_pos up 3)]
  let a := k - q
  have sub : q ≤ k := by exact_mod_cast (show (q : ℝ) ≤ k by linarith)
  have ca : (a : ℝ) = k - (q : ℝ) := Nat.cast_sub sub
  have wall : (q : ℝ) * c + s = L - a := by change _ = k - u ^ 3 - a; linarith
  have wide : c + (q : ℝ) * s ≤ a := by linarith
  have le : L < k := by change (k : ℝ) - u ^ 3 < k; linarith [pow_pos up 3]
  refine ⟨by linarith [mul_pos qp cp, Nat.cast_nonneg (α := ℝ) a], le, arccos c, ?_⟩
  apply (square cp sp unit wall wide).lower
  have bal : 2 * (k : ℝ) * (2 * u) + 2 * q ≤ 4 * x + 2 * u := by
    apply le_of_mul_le_mul_left _ qp
    linarith only [sqx, qu, congrArg (fun v : ℝ => k * v) qu,
      mul_nonneg (show 0 ≤ 1 - (x - q) by linarith) (show 0 ≤ 1 + (x - q) by linarith)]
  have su : u < s := lt_of_mul_lt_mul_left (by linarith only [qu, steep]) qp.le
  have save : u < (q : ℝ) * s ^ 2 := by nlinarith
  change (k : ℝ) ^ 2 - (4 * x + 2) ≤ (k - u ^ 3 - s) ^ 2 - q * (2 + s * c - 2 * s ^ 2)
  linarith only [bal, save, mul_le_mul_of_nonneg_left cl (mul_pos qp sp).le, qs,
    mul_lt_mul_of_pos_left short (show (0 : ℝ) < k by linarith), sq_nonneg (u ^ 3 + s)]

/-- All grids, no asymptotic threshold. The packing includes only upright tiles
and tiles at the single angle β. -/
theorem compression_witness {k : ℕ} (hk : 1 ≤ k) :
    ∃ (L β : ℝ) (n : ℕ) (P : Packing (Fin n) L L), 0 ≤ L ∧ L < k ∧
      (k : ℝ) ^ 2 - n ≤ 4 * √(2 * k) + 2 ∧ ∀ i, (P.tile i).angle ∈ ({0, β} : Set ℝ) := by
  rcases le_or_gt 6 k with big | small
  · obtain ⟨lp, short, β, fit⟩ := compression_fits big
    obtain ⟨n, P, count, ang⟩ := fit.toPacking
    exact ⟨_, β, n, P, lp, short, by linarith, ang⟩
  have kp : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have kl : (k : ℝ) ≤ 5 := by exact_mod_cast (show k ≤ 5 by omega)
  have ca : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk]; norm_num
  obtain ⟨n, P, count, ang⟩ :=
    (Fits.grid (by simp : 0 ∈ ({0, (0 : ℝ)} : Set ℝ)) (k - 1) (k - 1)).toPacking
  have sl : (k : ℝ) ≤ 2 * √(2 * k) := by
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 * k by positivity), sqrt_nonneg (2 * (k : ℝ))]
  refine ⟨_, 0, n, P, by positivity, by linarith, ?_, ang⟩
  rw [ca] at count
  nlinarith

end SquarePacking.Goebel.Bands

namespace SquarePacking.Deficiency

/-- Disregarding orientations gives an explicit bound for ordinary deficiency. -/
theorem packingDeficiency_sqrt_upper {k : ℕ} (hk : 1 ≤ k) :
    (packingDeficiency k : ℝ) ≤ 4 * Real.sqrt (2 * k) + 2 := by
  obtain ⟨_, _, _, P, hL, lt, loss, _⟩ := Goebel.Bands.compression_witness hk
  have hn := P.card_le_strictPackingNumber hL lt
  rw [Fintype.card_fin] at hn
  rw [packingDeficiency_real]
  exact (sub_le_sub_left (Nat.cast_le.mpr hn) _).trans loss

end SquarePacking.Deficiency
