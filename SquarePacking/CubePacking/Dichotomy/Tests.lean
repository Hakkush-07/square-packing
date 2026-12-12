module

public import SquarePacking.CubePacking.Dichotomy.Arithmetic
public import SquarePacking.CubePacking.Dichotomy.ScoreTest
public import SquarePacking.CubePacking.Sections.SquareDirections

/-! # Homogeneous inequalities for the orientation certificate

All six inputs have the same scale. The formulas for the physical score and
the square widths can therefore be checked by integer multiplication and comparison.
-/

@[expose] public section

namespace SquarePacking.CubePacking.Dichotomy

local macro "unscale " h:term " by " n:num " with " pos:term : tactic =>
  `(tactic| (apply (mul_le_mul_iff_left₀ (pow_pos $pos $n)).mp; linarith only [$h]))

private theorem max_scale (x y d : ℝ) (hd : 0 ≤ d) : max (x * d) (y * d) = max x y * d :=
  (max_mul_of_nonneg _ _ hd).symm

private theorem score_sound {a b c d k r x : ℝ} (hd : 0 < d) (l u e : Polynomial)
    (hl : l.value (scaled a b c d k r) = (b + c - x) * (8 * d))
    (hu : u.value (scaled a b c d k r) = (x - a) * (8 * d))
    (he : e.value (scaled a b c d k r) = (3 * (1 + 2 * x - (b + c)) - 5 * a) * (8 * d))
    (h : (score l u e).holds (scaled a b c d k r)) : ScoreTest a b c x := by
  let L := max 0 (b + c - x)
  let U := max 0 (x - a)
  let E := 3 * (1 + 2 * x - (b + c)) - 5 * a
  let v := scaled a b c d k r
  have hpos (t : ℝ) : max 0 (t * (8 * d)) = max 0 t * (8 * d) := by
    simpa using max_scale 0 t (8 * d) (by positivity)
  simp only [score, Test.holds, Polynomial.value, scaled, inputs, Nat.cast_ofNat,
    Nat.cast_zero] at h
  change 3 * d * (max 0 (l.value v) + max 0 (u.value v)) ≤ (b * d) * e.value v ∨
    3 * d * (max 0 (l.value v) * max 0 (l.value v) + max 0 (u.value v) * max 0 (u.value v)) ≤
      16 * (b * d) * (c * d) * e.value v at h
  rw [show l.value v = _ from hl, show u.value v = _ from hu, show e.value v = _ from he,
    hpos, hpos] at h
  change 3 * d * (L * (8 * d) + U * (8 * d)) ≤ (b * d) * (E * (8 * d)) ∨
    3 * d * (L * (8 * d) * (L * (8 * d)) + U * (8 * d) * (U * (8 * d))) ≤
      16 * (b * d) * (c * d) * (E * (8 * d)) at h
  change 3 * (L + U) ≤ b * E ∨ 3 * (L ^ 2 + U ^ 2) ≤ 2 * b * c * E
  rcases h with h | h
  · left
    apply (mul_le_mul_iff_left₀ (show 0 < 8 * d ^ 2 by positivity)).mp
    linarith only [h]
  · right
    apply (mul_le_mul_iff_left₀ (show 0 < 64 * d ^ 3 by positivity)).mp
    linarith only [h]

theorem bottom_sound {a b c d k r : ℝ} (hd : 0 < d) (h : bottom.holds (scaled a b c d k r)) :
    ScoreTest a b c (a + b + c - 1) := by
  apply score_sound hd _ _ _ _ _ _ h
  · change 8 * (d - a * d) = _; ring
  · change 8 * (b * d + c * d - d) = _; ring
  · change 8 * (a * d + 3 * (b * d + c * d) - 3 * d) = _; ring

theorem enough_sound {a b c d k r : ℝ} (hd : 0 < d) (h : enough.holds (scaled a b c d k r)) :
    7 / 4 - (a + b + c) ≤ k ∧ (1 / 4 ≤ k ∨ ScoreTest a b c ((a + b + c) / 2 - 1 / 8 + k / 2)) := by
  rcases h with ⟨hp, hm | hm⟩
  all_goals
    have hh : 7 - 4 * (a + b + c) ≤ 4 * k := by
      change 7 * d - 4 * (a * d + b * d + c * d) ≤ 4 * (k * d) at hp
      unscale hp by 1 with hd
    refine ⟨by linarith, ?_⟩
  · left
    change d ≤ 4 * (k * d) at hm
    have h₁ : 1 ≤ 4 * k := by unscale hm by 1 with hd
    linarith
  · right
    apply score_sound hd _ _ _ _ _ _ hm
    · change 4 * (b * d + c * d - a * d) + d - 4 * (k * d) = _; ring
    · change 4 * (b * d + c * d - a * d) - d + 4 * (k * d) = _; ring
    · change 18 * d - 16 * (a * d) + 24 * (k * d) = _; ring

theorem aligned_sound {a b c d k r : ℝ} (hd : 0 < d) (h : aligned.holds (scaled a b c d k r)) :
    AlignedTest a b c k r := by
  simp only [aligned, Test.holds, Polynomial.value_sub, Polynomial.value, scaled, inputs,
    Nat.cast_ofNat, Nat.cast_zero] at h
  change 0 < r * d ∧ r * d * (r * d) ≤ d * d - c * d * (c * d) ∧
    2 * (a * d) * (c * d) * d ≤ b * d * (d * d - c * d * (c * d)) ∧
    k * d ≤ a * d + b * d + c * d ∧
    2 * (a * d * (b * d) * d + c * d * (d * d - c * d * (c * d))) ≤
      (a * d + b * d + c * d - k * d) * (r * d) * d at h
  obtain ⟨hr, hs, hw, hk, hn⟩ := h
  refine ⟨(mul_pos_iff_of_pos_right hd).mp hr, ?_, ?_, ?_, ?_⟩
  · unscale hs by 2 with hd
  · unscale hw by 3 with hd
  · have hh : k ≤ a + b + c := by unscale hk by 1 with hd
    linarith
  · unscale hn by 3 with hd

theorem diagonal_sound {a b c d k r : ℝ} (hd : 0 < d) (h : diagonal.holds (scaled a b c d k r)) :
    DiagonalTest a b c k r := by
  simp only [diagonal, Test.holds, Polynomial.value_sub, Polynomial.value, scaled, inputs,
    Nat.cast_ofNat, Nat.cast_zero] at h
  let S := b * d + c * d
  change 0 < r * d ∧ 2 * (r * d) * (r * d) ≤ 2 * d * d - S * S ∧
    S * (d * d + 2 * (c * d) * (c * d)) ≤ 4 * (c * d) * d * d ∧
    2 * (a * d) * (a * d) * S * S ≤ d * d * (2 * d * d - S * S) ∧
    k * d ≤ a * d + b * d + c * d ∧
    (a * d) * max ((a * d) * S) ((b * d - c * d) * d) +
      (b * d) * max (d * d - (b * d) * S) (a * d * d) +
      (c * d) * max (d * d - (c * d) * S) (a * d * d) ≤
        (a * d + b * d + c * d - k * d) * (r * d) * d at h
  obtain ⟨hr, hs, hw₁, hw₂, hk, hn⟩ := h
  dsimp only [S] at hs hw₁ hw₂ hn
  refine ⟨(mul_pos_iff_of_pos_right hd).mp hr, ?_, ?_, ?_, ?_, ?_⟩
  · unscale hs by 2 with hd
  · unscale hw₁ by 3 with hd
  · unscale hw₂ by 4 with hd
  · have hh : k ≤ a + b + c := by unscale hk by 1 with hd
    linarith
  · have h₁ : a * d * (b * d + c * d) = a * (b + c) * d ^ 2 := by ring
    have h₂ : (b * d - c * d) * d = (b - c) * d ^ 2 := by ring
    have h₃ : d * d - b * d * (b * d + c * d) = (1 - b * (b + c)) * d ^ 2 := by ring
    have h₄ : d * d - c * d * (b * d + c * d) = (1 - c * (b + c)) * d ^ 2 := by ring
    have h₅ : a * d * d = a * d ^ 2 := by ring
    rw [h₁, h₂, h₃, h₄, h₅, max_scale _ _ _ (sq_nonneg d), max_scale _ _ _ (sq_nonneg d),
      max_scale _ _ _ (sq_nonneg d)] at hn
    unfold diagonalNumerator
    unscale hn by 3 with hd

end SquarePacking.CubePacking.Dichotomy
