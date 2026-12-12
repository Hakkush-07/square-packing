module

public import SquarePacking.HypercubePacking.Basic
import Mathlib.Tactic.Linarith

/-! # Concentration in two entries of a short row

In an orthogonal matrix of row width at most 38/25, remove one entry of known
size and the largest remaining entry. A quadratic comparison bounds the sum of
absolute values in the tail. We use exact rational endpoints throughout.
-/

@[expose] public section
noncomputable section

open Finset

namespace SquarePacking.HypercubePacking.CommonBall

variable {d : ℕ}

/-- Matrix of a rotation or reflection in container coordinates. -/
structure Frame (d : ℕ) where
  a : Fin d → Fin d → ℝ
  row : ∀ i, ∑ j, a i j ^ 2 = 1
  col : ∀ j, ∑ i, a i j ^ 2 = 1
  rows : ∀ {i k}, i ≠ k → ∑ j, a i j * a k j = 0
  cols : ∀ {y z}, y ≠ z → ∑ i, a i y * a i z = 0
  width : ∀ i, ∑ j, |a i j| ≤ 38 / 25

/-- A large pair has controlled sizes and uses most of the squared column norm. -/
theorem pair_bounds {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u)
    (hbig : 25 / 19 < t + u) (hsq : t ^ 2 + u ^ 2 ≤ 1) :
    0.398 < t ∧ t < 0.708 ∧ 0.657 < u ∧ u < 0.918 ∧
    0.365 < t * u ∧ 0.865 < t ^ 2 + u ^ 2 ∧ t + u ≤ 25 / 19 + 0.099 := by
  have h : (25 / 19 : ℝ) ^ 2 < (t + u) ^ 2 := pow_lt_pow_left₀ hbig (by norm_num) (by decide)
  have ht' : 0.398 < t := by
    by_contra! he
    nlinarith only [hsq, sq_nonneg (t - 0.398), sq_nonneg (u - (25 / 19 - 0.398)), hbig, he]
  have hu' : u < 0.918 := by
    by_contra! he
    nlinarith only [hsq, sq_nonneg (u - 0.918), sq_nonneg (t - (25 / 19 - 0.918)), hbig, he]
  refine ⟨ht', ?_, by linarith, hu', ?_, ?_, ?_⟩
  · nlinarith [mul_self_le_mul_self ht htu]
  · nlinarith only [hsq, h]
  · nlinarith only [h, sq_nonneg (t - u)]
  · nlinarith only [hsq, sq_nonneg (t - u), sq_nonneg (t + u - 1.4143)]

/-- The sum of a finite family split at two distinguished positions. -/
theorem split_sum (f : Fin d → ℝ) {i k : Fin d} (hik : i ≠ k) :
    ∑ l, f l = f i + f k + ∑ l ∈ (univ.erase i).erase k, f l := by
  rw [add_assoc, add_sum_erase _ _ (mem_erase.mpr ⟨hik.symm, mem_univ _⟩),
    add_sum_erase _ _ (mem_univ _)]

theorem two_le_sum (f : Fin d → ℝ) (hf : ∀ l, 0 ≤ f l) {i k : Fin d} (hik : i ≠ k) :
    f i + f k ≤ ∑ l, f l := by
  rw [split_sum f hik]
  exact le_add_of_nonneg_right (sum_nonneg fun l _ => hf l)

namespace Frame

variable (U : Frame d)

theorem pair_sq {i k : Fin d} (hik : i ≠ k) (y : Fin d) :
    |U.a i y| ^ 2 + |U.a k y| ^ 2 ≤ 1 := by
  simpa only [sq_abs, U.col] using
    two_le_sum (fun j => U.a j y ^ 2) (fun _ => sq_nonneg _) hik

theorem other_sq {i k l : Fin d} (hik : i ≠ k) (hli : l ≠ i) (hlk : l ≠ k) (y : Fin d) :
    |U.a i y| ^ 2 + |U.a k y| ^ 2 + |U.a l y| ^ 2 ≤ 1 := by
  simp only [sq_abs]
  rw [← U.col y, split_sum (fun j => U.a j y ^ 2) hik]
  exact add_le_add le_rfl (single_le_sum (f := fun j => U.a j y ^ 2)
    (fun j _ => sq_nonneg _) (mem_erase.mpr ⟨hlk, mem_erase.mpr ⟨hli, mem_univ _⟩⟩))

def tail (i y z : Fin d) : ℝ := ∑ j ∈ (univ.erase y).erase z, |U.a i j|

theorem tail_nonneg (i y z : Fin d) : 0 ≤ U.tail i y z := sum_nonneg fun _ _ => abs_nonneg _

theorem le_tail (i : Fin d) {y z j : Fin d} (hy : j ≠ y) (hz : j ≠ z) :
    |U.a i j| ≤ U.tail i y z :=
  single_le_sum (f := fun l => |U.a i l|) (fun _ _ => abs_nonneg _)
    (mem_erase.mpr ⟨hz, mem_erase.mpr ⟨hy, mem_univ _⟩⟩)

theorem row_width (i : Fin d) {y z : Fin d} (hne : y ≠ z) :
    |U.a i y| + |U.a i z| + U.tail i y z ≤ 38 / 25 := by
  rw [tail, ← split_sum (fun j => |U.a i j|) hne]
  exact U.width i

theorem row_sq (i : Fin d) {y z : Fin d} (hne : y ≠ z) :
    |U.a i y| ^ 2 + |U.a i z| ^ 2 ≤ 1 ∧ 1 ≤ |U.a i y| ^ 2 + |U.a i z| ^ 2 + U.tail i y z ^ 2 := by
  have h := U.row i
  rw [split_sum _ hne] at h
  have ht := sum_sq_le_sq_sum_of_nonneg (s := (univ.erase y).erase z)
    (f := fun j => |U.a i j|) fun _ _ => abs_nonneg _
  simp only [sq_abs] at ht ⊢
  unfold tail
  have hn := sum_nonneg (s := (univ.erase y).erase z)
    (f := fun j => U.a i j ^ 2) fun _ _ => sq_nonneg _
  constructor <;> linarith only [h, ht, hn]

/-- The largest entry outside column `y` also controls the second moment of that row. -/
theorem peak {i y : Fin d} (hv : |U.a i y| < 1) :
    ∃ z, y ≠ z ∧ 1 ≤ |U.a i y| ^ 2 + |U.a i z| * (38 / 25 - |U.a i y|) := by
  have hr := U.row i
  rw [← add_sum_erase _ _ (mem_univ y)] at hr
  have hne : (univ.erase y).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hr
    nlinarith only [hr, sq_abs (U.a i y), pow_lt_pow_left₀ hv (abs_nonneg _) (by decide : 2 ≠ 0)]
  obtain ⟨z, hz, hm⟩ := exists_max_image _ (fun j => |U.a i j|) hne
  refine ⟨z, (mem_erase.mp hz).1.symm, ?_⟩
  have hb := sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hm j hj) (abs_nonneg (U.a i j))
  simp only [← sq, sq_abs, ← mul_sum] at hb
  have hw := U.width i
  rw [← add_sum_erase _ _ (mem_univ y)] at hw
  have hc := mul_le_mul_of_nonneg_left (show ∑ j ∈ univ.erase y, |U.a i j| ≤
    38 / 25 - |U.a i y| by linarith only [hw]) (abs_nonneg (U.a i z))
  rw [sq_abs]
  linarith only [hr, hb, hc]

/-- Comparing two possible splits of the remaining row width avoids square roots. -/
theorem tail_bound {i y z : Fin d} (hyz : y ≠ z)
    (hp : 1 ≤ |U.a i y| ^ 2 + |U.a i z| * (38 / 25 - |U.a i y|)) {b : ℝ}
    (hb : 2 * b ≤ 38 / 25 - |U.a i y|)
    (ht : |U.a i y| ^ 2 + (38 / 25 - |U.a i y| - b) ^ 2 + b ^ 2 < 1) :
    U.tail i y z ≤ b := by
  let a := 38 / 25 - |U.a i y|
  let r := |U.a i z|
  have hw : U.tail i y z ≤ a - r := by dsimp [a, r]; linarith only [U.row_width i hyz]
  have hs : |U.a i y| ^ 2 + r ^ 2 + (a - r) ^ 2 ≥ 1 :=
    (U.row_sq i hyz).2.trans (add_le_add le_rfl (pow_le_pow_left₀ (U.tail_nonneg ..) hw _))
  change |U.a i y| ^ 2 + (a - b) ^ 2 + b ^ 2 < 1 at ht
  change 2 * b ≤ a at hb
  change 1 ≤ |U.a i y| ^ 2 + r * a at hp
  have ha : 0 ≤ a := by
    have := U.tail_nonneg i y z
    have hr : 0 ≤ r := abs_nonneg _
    linarith
  have hr : b ≤ r := by
    by_contra! h
    have hn : 0 ≤ a - b := by linarith
    nlinarith only [hp, ht, mul_le_mul_of_nonneg_right h.le ha,
      mul_nonneg hn (sub_nonneg.mpr hb)]
  by_contra! h
  nlinarith only [hs, ht, mul_nonneg (sub_nonneg.mpr hr)
    (sub_nonneg.mpr (show b ≤ a - r from h.le.trans hw))]

/-- In the large-second-entry case the first row has a particularly large peak. -/
theorem first_peak {i y : Fin d} (lo : 0.398 < |U.a i y|) (hi : |U.a i y| < 0.708) :
    ∃ z, y ≠ z ∧ U.tail i y z ≤ 0.236 ∧
      (|U.a i y| ≤ 0.475 → 0.860 < |U.a i z|) := by
  obtain ⟨z, hyz, hp⟩ := U.peak (hi.trans (by norm_num : (0.708 : ℝ) < 1))
  refine ⟨z, hyz, U.tail_bound hyz hp (by linarith) ?_, ?_⟩
  · nlinarith only [mul_nonneg (sub_nonneg.mpr lo.le) (sub_nonneg.mpr hi.le)]
  intro hu
  let b := 0.236 - 0.65 * (|U.a i y| - 0.398)
  have hprod := mul_nonneg (sub_nonneg.mpr lo.le) (sub_nonneg.mpr hu)
  have ht : U.tail i y z ≤ b := by
    apply U.tail_bound hyz hp
    · dsimp [b]; linarith
    · dsimp [b]; nlinarith only [hprod]
  have hs : |U.a i y| ^ 2 + b ^ 2 < 1 - 0.860 ^ 2 := by dsimp [b]; nlinarith only [hprod]
  have hh := pow_le_pow_left₀ (U.tail_nonneg ..) ht 2
  nlinarith only [hs, hh, (U.row_sq i hyz).2, abs_nonneg (U.a i z)]

theorem second_peak {i y : Fin d} (lo : 0.657 < |U.a i y|) (hi : |U.a i y| ≤ 0.88) :
    ∃ z, y ≠ z ∧ U.tail i y z ≤ 0.219 := by
  obtain ⟨z, hyz, hp⟩ := U.peak (hi.trans_lt (by norm_num : (0.88 : ℝ) < 1))
  refine ⟨z, hyz, U.tail_bound hyz hp (by linarith) ?_⟩
  nlinarith only [mul_nonneg (sub_nonneg.mpr lo.le) (sub_nonneg.mpr hi)]

end Frame
end SquarePacking.HypercubePacking.CommonBall
