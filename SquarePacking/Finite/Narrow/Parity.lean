module

public import SquarePacking.Finite.Narrow.Variation
import Mathlib.Tactic.Linarith

/-! # Parity and interpolation in the strip width -/

@[expose] public section
noncomputable section

namespace SquarePacking.Narrow

open Finset Real

private theorem alternate (g : ℕ → ℝ) (k : ℕ) :
    |g 0 - (-1 : ℝ) ^ k * g k| ≤ ∑ i ∈ range k, |g i + g (i + 1)| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have eq : g 0 - (-1 : ℝ) ^ (k + 1) * g (k + 1) =
        g 0 - (-1 : ℝ) ^ k * g k + (-1 : ℝ) ^ k * (g k + g (k + 1)) := by ring
    rw [eq]
    apply (abs_add_le _ _).trans
    simpa [abs_mul] using add_le_add_left ih |(-1 : ℝ) ^ k * (g k + g (k + 1))|

private theorem strong {k : ℕ} (hk : 1 ≤ k) {W X : ℝ} (eq : zigzag k W = (k : ℝ) + 2)
    (hi : W ≤ 2) (hx : 0 ≤ X) (hx' : X ≤ 1) :
    (k : ℝ) + 2 ≤ 2 + 2 * alpha W * X + k * floorCost W X + (1 - floorCost W X) := by
  have pos : 0 ≤ alpha W := by unfold alpha; linarith
  have a := mul_nonneg pos hx
  by_cases trivialCost : floorCost W X = 1
  · rw [trivialCost]
    linarith
  have xp : 0 < X := hx.lt_of_ne (fun e => trivialCost (by simp [floorCost, ← e]))
  have e : floorCost W X = step W X := by
    unfold floorCost at trivialCost ⊢
    rw [ite_eq_right xp.ne'] at trivialCost ⊢
    exact min_eq_right (le_of_not_ge (fun h => trivialCost (min_eq_left h)))
  rw [e]
  rcases hk.eq_or_lt with rfl | hk
  · norm_num
    linarith
  have k2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have kp : (0 : ℝ) < k := by linarith
  have id : (k : ℝ) * (1 - (2 * √2 - W)) = 2 * alpha W := by
    unfold zigzag at eq
    unfold alpha
    linarith
  apply le_of_mul_le_mul_left _ kp
  have lower := mul_le_mul_of_nonneg_left (step_bound hi xp hx')
    (mul_nonneg kp.le (show 0 ≤ (k : ℝ) - 1 by linarith))
  have s := mul_nonneg pos (sq_nonneg ((k : ℝ) * (1 - X) - 2))
  have t := mul_nonneg (mul_nonneg kp.le (sub_nonneg.mpr k2))
    (mul_nonneg pos (sq_nonneg (1 - X)))
  linarith only [lower, s, t, id, congrArg (fun z : ℝ => k * z) id]

private theorem at_threshold (h : LocalBounds) {k : ℕ} (odd : Odd k) (m θ : ℕ → ℝ) :
    (k : ℝ) + 2 ≤ total k (threshold k) m θ := by
  have hk : 1 ≤ k := odd.pos
  obtain ⟨lo, hi, eq⟩ := threshold_spec hk
  have r := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have p : 0 < 3 - 2 * √2 := by nlinarith
  have small : threshold k ≤ 23 / 12 := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have b := div_le_div_of_nonneg_left p.le (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ k + 1 by linarith)
    unfold threshold
    nlinarith only [r, b]
  have large : 2 * √2 - 1 ≤ threshold k := by
    unfold threshold
    exact le_add_of_nonneg_right (by positivity)
  let W := threshold k
  by_cases good : ∃ i < k, 1 + alpha W * |fold (m i) - fold (m (i + 1))| ≤
      cost W (m i) (m (i + 1)) (θ (i + 1))
  · obtain ⟨i, hi', hit⟩ := good
    obtain ⟨j, hj, top⟩ := peak k m
    let bonus := fun l : ℕ => if l = i then 1 - floorCost W (fold (m j)) else 0
    have H := variation_bound h m θ lo hi.le hj top bonus (by
      intro l _
      by_cases a : l = i
      · subst l
        right
        simpa [bonus, W] using hit
      · exact .inl (by simp [bonus, a]))
    have he : ∑ l ∈ range k, bonus l = 1 - floorCost W (fold (m j)) := by
      simp [bonus, hi']
    rw [he] at H
    exact (strong hk eq hi.le (fold_bounds _).1 (fold_bounds _).2.1).trans H
  have bound (i : ℕ) (hi' : i ∈ range k) :
      2 * √2 - W + alpha W * |parity (m i) + parity (m (i + 1))| ≤
        cost W (m i) (m (i + 1)) (θ (i + 1)) :=
    (h.oddTile _ _ _ _ large small).resolve_left (fun a => good ⟨i, mem_range.mp hi', a⟩)
  have sum := sum_le_sum bound
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at sum
  have alt := alternate (fun i => parity (m i)) k
  rw [odd.neg_one_pow, neg_one_mul, sub_neg_eq_add] at alt
  have pos : 0 ≤ alpha W := by unfold alpha W; linarith
  change (k : ℝ) + 2 ≤ total k W m θ
  have e : 2 + 2 * alpha W + k * (2 * √2 - W) = (k : ℝ) + 2 := by
    unfold zigzag at eq
    unfold alpha W
    linarith
  unfold total
  linarith only [sum, e, h.endTile W (m 0) (θ 0), end_right h W (m k) (θ (k + 1)),
    mul_le_mul_of_nonneg_left ((neg_le_abs _).trans alt) pos,
    mul_le_mul_of_nonneg_left (parity_bound (m 0)) pos,
    mul_le_mul_of_nonneg_left (parity_bound (m k)) pos]


private theorem at_two (h : LocalBounds) (k : ℕ) (m θ : ℕ → ℝ) :
    zigzag k 2 ≤ total k 2 m θ := by
  obtain ⟨X, hx, hx', bound⟩ := folded_bound h k m θ (by norm_num : (1 : ℝ) ≤ 2) le_rfl
  have H : 2 * √2 - 2 ≤ floorCost 2 X := by
    have one : 2 * √2 - 2 ≤ 1 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    unfold floorCost
    split
    · exact one
    · refine le_min one ?_
      have est := step_bound le_rfl (hx.lt_of_ne (Ne.symm (by assumption))) hx' (W := 2)
      norm_num [alpha] at est
      linarith only [est]
  unfold zigzag
  unfold alpha at bound
  linarith [mul_le_mul_of_nonneg_left H (Nat.cast_nonneg (α := ℝ) k)]

private theorem affine (k : ℕ) (m θ : ℕ → ℝ) :
    ∃ A B : ℝ, 0 ≤ B ∧ ∀ W, total k W m θ = A - W * B := by
  let changeRate := fun a b : ℝ => |a - b| / 2
  have lin (W a b t : ℝ) : cost W a b t = cost 0 a b t - W * changeRate a b := by
    unfold cost changeRate
    ring
  refine ⟨total k 0 m θ,
    changeRate 0 (m 0) + (∑ i ∈ range k, changeRate (m i) (m (i + 1))) +
      changeRate (m k) 0, ?_, ?_⟩
  · unfold changeRate
    positivity
  intro W
  simp only [total, lin W, sum_sub_distrib, ← mul_sum]
  ring

/-- Width two is used only in the algebraic cost inequality. At that width
the geometric reduction to a single ordered sequence is no longer valid. -/
theorem odd_lower (h : LocalBounds) {k : ℕ} {W : ℝ} (m θ : ℕ → ℝ) (odd : Odd k)
    (hi : W ≤ 2) : min ((k : ℝ) + 2) (zigzag k W) ≤ total k W m θ := by
  obtain ⟨A, B, pos, line⟩ := affine k m θ
  have atC := at_threshold h odd m θ
  have atT := at_two h k m θ
  obtain ⟨_, lt, eq⟩ := threshold_spec (show 1 ≤ k from odd.pos)
  rw [line] at atC atT ⊢
  rcases le_total W (threshold k) with le | le
  · exact (min_le_left _ _).trans (atC.trans (by linarith [mul_le_mul_of_nonneg_right le pos]))
  · apply (min_le_right _ _).trans
    apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
    rw [← eq] at atC
    unfold zigzag at *
    linarith only [mul_le_mul_of_nonneg_left atC (sub_nonneg.mpr hi),
      mul_le_mul_of_nonneg_left atT (sub_nonneg.mpr le)]

theorem lower {k : ℕ} {W H : ℝ} (h : LocalBounds) (lo : 1 ≤ W) (hi : W < 2)
    (P : Packing (Fin (k + 2)) W H) : Admissible k W H := by
  obtain ⟨m, θ, e⟩ := walk P hi
  by_cases odd : Odd k
  · rcases min_le_iff.mp ((odd_lower h m θ odd hi.le).trans e) with a | a
    · exact .inl a
    · exact .inr ⟨1, one_pos, le_rfl, fun _ => rfl, (height_one k W).le.trans a⟩
  rcases even_lower h m θ odd lo hi.le with a | ⟨x, p, q, r, a⟩
  · exact .inl (a.trans e)
  · exact .inr ⟨x, p, q, r, a.trans e⟩

end SquarePacking.Narrow
