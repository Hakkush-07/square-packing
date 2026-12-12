module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt

/-! # Analytic bounds for the two counting planes -/

@[expose] public section

namespace SquarePacking.CubePacking

/-- The elementary bounds on the distribution function of two weighted uniforms.
A bound requiring a positive denominator is used only when that denominator is positive. -/
structure TailBounds (F : ℝ → ℝ) (b c : ℝ) : Prop where
  mono : Monotone F
  zero (t : ℝ) (ht : t ≤ 0) : F t ≤ 0
  one (t : ℝ) : F t ≤ 1
  linear (t : ℝ) (ht : 0 ≤ t) (hb : 0 < b) : F t ≤ t / b
  quadratic (t : ℝ) (ht : 0 ≤ t) (hb : 0 < b) (hc : 0 < c) : F t ≤ t ^ 2 / (2 * b * c)

namespace SectionArea

/-- The chord from zero to the median bounds the lower tail of two uniforms. -/
def HalfTail (F : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ y, 0 ≤ y → y ≤ t / 2 → 0 < t → F y ≤ y / t

private theorem pos_part_tails {F : ℝ → ℝ} {b c a x L : ℝ}
    (hF : TailBounds F b c) (hhalf : HalfTail F (b + c)) (ht : 0 < b + c)
    (hL : 0 ≤ L) (hh : L ≤ (b + c) / 2) (hy : b + c - x ≤ L)
    (hz : x - a ≤ L) (hs : b + c - a ≤ L) :
    F (b + c - x) + F (x - a) ≤ L / (b + c) := by
  have bd (y : ℝ) (h : y ≤ L) : F y ≤ max 0 y / (b + c) := by
    rcases le_total y 0 with hn | hp
    · simpa [max_eq_left hn] using hF.zero y hn
    · simpa [max_eq_right hp] using hhalf y hp (h.trans hh) ht
  have h := add_le_add (bd _ hy) (bd _ hz)
  rw [← add_div] at h
  apply h.trans (div_le_div_of_nonneg_right _ ht.le)
  rcases le_total (b + c - x) 0 with h₁ | h₁ <;> rcases le_total (x - a) 0 with h₂ | h₂ <;>
    simp [h₁, h₂] <;> linarith

private theorem large_tail_sum {F : ℝ → ℝ} {a b c x : ℝ}
    (hF : TailBounds F b c) (hcb : c ≤ b) (hba : b ≤ a)
    (ha : 1 / 2 ≤ a) (ha₁ : a ≤ 1) (ht : 1 < b + c)
    (hl : a + b + c - 1 ≤ x) (hu : x ≤ 1) :
    F (b + c - x) + F (x - a) ≤ 1 - a := by
  have hb : 0 < b := by linarith
  have hc' : 0 < c := by linarith
  have step (y : ℝ) (hn : 0 ≤ y) (hy : y ≤ 1 - a) :
      F y ≤ (1 - a) * y / (2 * b * c) := by
    apply (hF.quadratic y hn hb hc').trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [mul_nonneg hn (sub_nonneg.mpr hy)]
  have h := add_le_add (step (b + c - x) (by linarith) (by linarith))
    (step (x - a) (by linarith) (by linarith))
  rw [← add_div] at h
  apply h.trans ((div_le_iff₀ (by positivity)).mpr ?_)
  have hbc : a * (b + c - a) ≤ b * c := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr (hcb.trans hba))]
  have ht' : 0 ≤ b + c - a := by linarith
  have h₂ : b + c - a ≤ 2 * b * c := by nlinarith [mul_nonneg ht' (sub_nonneg.mpr ha)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha₁) (sub_nonneg.mpr h₂)]

private theorem short_extent {a b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (hu : a ^ 2 + b ^ 2 + c ^ 2 = 1) (ht : b + c ≤ 1) :
    a * (b + c) ≤ (a + b + c) / 2 - 1 / 8 ∧
    7 / 8 - a ≤ (1 - a) * (b + c) := by
  let t := b + c
  have hb := hc.trans hcb
  have ha := hb.trans hba
  have ht₀ : 0 ≤ t := add_nonneg hb hc
  have ha₁ : a ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg (a - 1)]
  have ht₁ : t ≤ 1 := ht
  have hnorm : 2 * a ^ 2 + t ^ 2 ≤ 2 := by dsimp [t]; nlinarith [sq_nonneg (b - c)]
  have hunit : 1 ≤ a ^ 2 + t ^ 2 := by dsimp [t]; nlinarith [mul_nonneg hb hc]
  have hsum : 1 ≤ a + t := by
    nlinarith [mul_nonneg ha ht₀, mul_nonneg ha (sub_nonneg.mpr ha₁),
      mul_nonneg ht₀ (sub_nonneg.mpr ht₁)]
  have hr := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  have hr₀ := Real.sqrt_nonneg 2
  have hr₁ : 1 ≤ Real.sqrt 2 := by nlinarith [sq_nonneg (Real.sqrt 2 - 1)]
  have hr₂ : Real.sqrt 2 ≤ 2 := by nlinarith [sq_nonneg (Real.sqrt 2 - 2)]
  have hlin : Real.sqrt 2 * a + t ≤ 2 := by
    have hn : (Real.sqrt 2 * a) ^ 2 + t ^ 2 ≤ 2 := by simpa only [mul_pow, hr] using hnorm
    nlinarith [sq_nonneg (Real.sqrt 2 * a - t), sq_nonneg (Real.sqrt 2 * a + t - 2)]
  have he : a + t - 1 ≤ Real.sqrt 2 / 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlin) hr₀, mul_nonneg (sub_nonneg.mpr ht₁)
      (show 0 ≤ 2 - Real.sqrt 2 by linarith), congrArg (· * a) hr]
  constructor
  · change a * t ≤ (a + b + c) / 2 - 1 / 8
    have hsq := sq_le_sq' (by linarith : -(Real.sqrt 2 / 2) ≤ a + t - 1) he
    dsimp [t] at *
    nlinarith only [hsq, hr, sq_nonneg (a - (b + c))]
  · change 7 / 8 - a ≤ (1 - a) * t
    have hprod : (1 - a ^ 2) * (1 - t ^ 2) ≤ 1 / 4 := by
      have hh : 0 ≤ 1 - a ^ 2 + (1 - t ^ 2) := by
        nlinarith [mul_self_le_mul_self ha ha₁, mul_self_le_mul_self ht₀ ht₁]
      have hsq := sq_le_sq' (by linarith : -1 ≤ 1 - a ^ 2 + (1 - t ^ 2))
        (by linarith : 1 - a ^ 2 + (1 - t ^ 2) ≤ 1)
      nlinarith only [hsq, sq_nonneg ((1 - a ^ 2) - (1 - t ^ 2))]
    have hden : 2 ≤ (1 + a) * (1 + t) := by nlinarith [mul_nonneg ha ht₀]
    have hp := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha₁) (sub_nonneg.mpr ht₁))
      (sub_nonneg.mpr hden)
    nlinarith only [hp, hprod]

/-- The `7/8` section of a cube at a wall has area at least one. These are the
two tails excluded from its projection onto the other intrinsic coordinates. -/
theorem selected_section_tails {a b c x : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (hu : a ^ 2 + b ^ 2 + c ^ 2 = 1) {F : ℝ → ℝ} (hF : TailBounds F b c)
    (hhalf : HalfTail F (b + c)) (hl : (a + b + c) / 2 - 1 / 8 ≤ x) (hx : x ≤ 7 / 8) :
    a + F (b + c - x) + F (x - a) ≤ 1 := by
  have hb := hc.trans hcb
  have ha := hb.trans hba
  have ha₁ : a ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg (a - 1)]
  have ha₂ : 1 / 2 ≤ a := by
    have h : 1 ≤ 3 * a ^ 2 := by
      nlinarith [mul_self_le_mul_self hc (hcb.trans hba), mul_self_le_mul_self hb hba]
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn.le) (show 0 ≤ 1 / 2 + a by linarith)]
  by_cases ht : b + c ≤ 1
  · obtain ⟨h₁, h₂⟩ := short_extent hc hcb hba hu ht
    rcases eq_or_lt_of_le (add_nonneg hb hc) with hz | ht'
    · have he : a = 1 := by
        have : b = 0 := by linarith
        have : c = 0 := by linarith
        nlinarith [sq_nonneg (a - 1)]
      linarith [hF.zero (b + c - x) (by linarith), hF.zero (x - a) (by linarith)]
    · have h := pos_part_tails (a := a) (x := x) hF hhalf ht'
        (mul_nonneg (sub_nonneg.mpr ha₁) ht'.le)
        (by nlinarith [mul_nonneg (sub_nonneg.mpr ha₂) ht'.le])
        (by linarith) (by linarith) (by nlinarith [mul_nonneg ha (sub_nonneg.mpr ht)])
      rw [mul_div_cancel_right₀ _ ht'.ne'] at h
      linarith
  · have he : a + b + c ≤ 7 / 4 := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a),
        sq_nonneg (a + b + c - 7 / 4)]
    linarith [large_tail_sum (x := x) hF hcb hba ha₂ ha₁ (lt_of_not_ge ht)
      (by linarith) (by linarith)]

/-- At the middle plane of a side-two box the projected section gives area at least `2/3`. -/
theorem middle_section_tails {a b c x : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a)
    (hu : a ^ 2 + b ^ 2 + c ^ 2 = 1) {F : ℝ → ℝ} (hF : TailBounds F b c)
    (hhalf : HalfTail F (b + c)) (hl : a + b + c - 1 ≤ x) (hx : x ≤ 1) :
    2 / 3 * a + F (b + c - x) + F (x - a) ≤ 1 := by
  have hb := hc.trans hcb
  have ha := hb.trans hba
  have ha₁ : a ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg (a - 1)]
  by_cases ht : b + c ≤ 1
  · rcases eq_or_lt_of_le (add_nonneg hb hc) with hz | ht'
    · have hb₀ : b = 0 := by linarith
      have hc₀ : c = 0 := by linarith
      have he : a = 1 := by nlinarith [sq_nonneg (a - 1)]
      linarith [hF.zero (b + c - x) (by linarith), hF.zero (x - a) (by linarith)]
    · have hh : 1 - a ≤ (b + c) / 2 := by
        apply (mul_le_mul_iff_left₀ (show 0 < 1 + a by linarith)).mp
        nlinarith [mul_nonneg hb (sub_nonneg.mpr hba),
          mul_nonneg hc (sub_nonneg.mpr (hcb.trans hba)),
          mul_nonneg ht'.le (sub_nonneg.mpr ha₁)]
      have h := pos_part_tails (a := a) (x := x) hF hhalf ht' (sub_nonneg.mpr ha₁) hh
        (by linarith) (by linarith) (by linarith)
      have hr : 0 ≤ 1 - 2 * a / 3 := by linarith
      have he : 0 ≤ (1 - a) * (2 * a / 9) * (1 + 2 * (1 - a) ^ 2) := by positivity
      have hs : (1 - a) ^ 2 ≤ ((1 - 2 * a / 3) * (b + c)) ^ 2 := by
        nlinarith only [he, mul_nonneg (sq_nonneg (1 - 2 * a / 3)) (mul_nonneg hb hc),
          congrArg (· * (1 - 2 * a / 3) ^ 2) hu]
      have hratio := (sq_le_sq₀ (sub_nonneg.mpr ha₁) (mul_nonneg hr ht'.le)).mp hs
      linarith [(div_le_iff₀ ht').mpr hratio]
  · have h₁ : 1 / 2 ≤ a := by
      by_contra! hn
      nlinarith [mul_self_le_mul_self hc (hcb.trans hba), mul_self_le_mul_self hb hba,
        mul_nonneg (sub_nonneg.mpr hn.le) (show 0 ≤ 1 / 2 + a by linarith)]
    linarith [large_tail_sum hF hcb hba h₁ ha₁ (lt_of_not_ge ht) hl hx]

end SectionArea
end SquarePacking.CubePacking
