module

public import SquarePacking.CubePacking.SquareSections.Corners
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! # Eight-corner test for the integrated area estimate

The two affine supports and the separately affine product bound combine
to a polynomial in 1, b, c, h and b*c. The two subtracted terms evaluate
the integrated positive part D at the true (unrounded) orientation.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.CubePacking.SquareSections

/-- The part of the test coming from the affine supports and the upper bound on `ab`. -/
structure SupportTerms where
  constant : ℝ
  b : ℝ
  c : ℝ
  h : ℝ
  bc : ℝ

def SupportTerms.eval (p : SupportTerms) (b c h : ℝ) : ℝ :=
  p.constant + p.b * b + p.c * c + p.h * h + p.bc * b * c

/-- Expanding the two affine supports and the product bound P in the paper. -/
theorem exists_supportTerms (r s u G k₀ kx kc l₀ lx lc : ℝ) :
    ∃ p : SupportTerms, ∀ b c h,
      p.eval b c h = (k₀ + kx * h + kc * c) +
        (l₀ + lx * (h + (1 - r * b - s * c) / u + b) + lc * c) -
        2 * (1 - G) * (b * (1 - s * c) - r * (2 * r * b - r ^ 2)) / u := by
  refine ⟨⟨k₀ + l₀ + lx / u - 2 * (1 - G) * r ^ 3 / u,
    lx * (1 - r / u) - 2 * (1 - G) * (1 - 2 * r ^ 2) / u,
    kc + lc - lx * s / u, kx + lx, 2 * (1 - G) * s / u⟩, ?_⟩
  intro b c h
  unfold SupportTerms.eval
  ring

def areaTest (p : SupportTerms) (D : ℝ × ℝ → ℝ) (b c h : ℝ) : ℝ :=
  p.eval b c h - D (h + √(1 - b ^ 2 - c ^ 2), c) - D (h + b, c)

private theorem square_chord {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (sum : t + s = 1)
    (x y : ℝ) : (t * x + s * y) ^ 2 ≤ t * x ^ 2 + s * y ^ 2 := by
  calc
    _ ≤ (t * x + s * y) ^ 2 + t * s * (x - y) ^ 2 :=
      le_add_of_nonneg_right (mul_nonneg (mul_nonneg ht hs) (sq_nonneg _))
    _ = (t * x ^ 2 + s * y ^ 2) * (t + s) := by ring
    _ = _ := by rw [sum, mul_one]

/-- The upper hemisphere is concave on its projected disk. -/
private theorem height_chord {b c B C t s : ℝ} (lo : b ^ 2 + c ^ 2 ≤ 1)
    (hi : B ^ 2 + C ^ 2 ≤ 1) (ht : 0 ≤ t) (hs : 0 ≤ s) (sum : t + s = 1) :
    t * √(1 - b ^ 2 - c ^ 2) + s * √(1 - B ^ 2 - C ^ 2) ≤
      √(1 - (t * b + s * B) ^ 2 - (t * c + s * C) ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have chord := square_chord ht hs sum (√(1 - b ^ 2 - c ^ 2)) (√(1 - B ^ 2 - C ^ 2))
  rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)] at chord
  linarith [square_chord ht hs sum b B, square_chord ht hs sum c C]

private theorem test_chord {D : ℝ × ℝ → ℝ} (cv : ConvexOn ℝ univ D)
    (dec : ∀ c, Antitone fun x => D (x, c)) (p : SupportTerms) {b c h B C H t s : ℝ}
    (lo : b ^ 2 + c ^ 2 ≤ 1) (hi : B ^ 2 + C ^ 2 ≤ 1) (axis : b = B ∨ c = C)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (sum : t + s = 1) :
    t * areaTest p D b c h + s * areaTest p D B C H ≤
      areaTest p D (t * b + s * B) (t * c + s * C) (t * h + s * H) := by
  have jensen (x X : ℝ) : D (t * x + s * X, t * c + s * C) ≤ t * D (x, c) + s * D (X, C) :=
    cv.2 (x := (x, c)) (y := (X, C)) trivial trivial ht hs sum
  have a := height_chord lo hi ht hs sum
  have lifted : t * (h + √(1 - b ^ 2 - c ^ 2)) + s * (H + √(1 - B ^ 2 - C ^ 2)) ≤
      t * h + s * H + √(1 - (t * b + s * B) ^ 2 - (t * c + s * C) ^ 2) := by linarith
  have first := (dec _ lifted).trans
    (jensen (h + √(1 - b ^ 2 - c ^ 2)) (H + √(1 - B ^ 2 - C ^ 2)))
  have second := jensen (h + b) (H + B)
  rw [show t * (h + b) + s * (H + B) = (t * h + s * H) + (t * b + s * B) by ring] at second
  have support : p.eval (t * b + s * B) (t * c + s * C) (t * h + s * H) =
      t * p.eval b c h + s * p.eval B C H := by
    rcases axis with rfl | rfl <;> unfold SupportTerms.eval <;> rw [eq_sub_of_add_eq sum] <;> ring
  unfold areaTest
  rw [support]
  linarith

/-- For the actual two subtracted area terms, convexity and monotonicity of D
give the corner test on any box whose projection lies in the unit disk. -/
theorem areaTest_nonneg_of_corners {D : ℝ × ℝ → ℝ} (cv : ConvexOn ℝ univ D)
    (dec : ∀ c, Antitone fun x => D (x, c)) (p : SupportTerms) {b₀ b₁ c₀ c₁ h₀ h₁ : ℝ}
    (disk : ∀ b ∈ Icc b₀ b₁, ∀ c ∈ Icc c₀ c₁, b ^ 2 + c ^ 2 ≤ 1)
    (corners : ∀ b ∈ ({b₀, b₁} : Set ℝ), ∀ c ∈ ({c₀, c₁} : Set ℝ),
      ∀ h ∈ ({h₀, h₁} : Set ℝ), 0 ≤ areaTest p D b c h)
    {b c h : ℝ} (hb : b ∈ Icc b₀ b₁) (hc : c ∈ Icc c₀ c₁) (hh : h ∈ Icc h₀ h₁) :
    0 ≤ areaTest p D b c h := by
  have fixed (t s x : ℝ) (sum : t + s = 1) : t * x + s * x = x := by rw [← add_mul, sum, one_mul]
  apply nonneg_of_eight_corners (F := areaTest p D) _ _ _ corners hb hc hh
  · intro C hC H _
    refine ⟨convex_Icc .., ?_⟩
    intro x hx y hy t s ht hs sum
    simpa only [smul_eq_mul, fixed _ _ _ sum] using
      test_chord cv dec p (h := H) (H := H) (disk _ hx C hC) (disk _ hy C hC)
        (Or.inr rfl) ht hs sum
  · intro B hB H _
    refine ⟨convex_Icc .., ?_⟩
    intro x hx y hy t s ht hs sum
    simpa only [smul_eq_mul, fixed _ _ _ sum] using
      test_chord cv dec p (h := H) (H := H) (disk B hB _ hx) (disk B hB _ hy)
        (Or.inl rfl) ht hs sum
  · intro B hB C hC
    refine ⟨convex_Icc .., ?_⟩
    intro x _ y _ t s ht hs sum
    simpa only [smul_eq_mul, fixed _ _ _ sum] using
      test_chord cv dec p (h := x) (H := y) (disk B hB C hC) (disk B hB C hC)
        (Or.inl rfl) ht hs sum

end SquarePacking.CubePacking.SquareSections
