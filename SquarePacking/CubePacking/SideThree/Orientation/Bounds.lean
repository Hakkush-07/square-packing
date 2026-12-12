module

public import SquarePacking.CubePacking.SideThree.Sorted
public import SquarePacking.CubePacking.SideThree.Orientation.Test

/-! # Real bounds certified by a terminal box -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Seventeen.Orientation

/-- Necessary conditions for the two shifted points to be missed. The signed
case distinguishes whether the first two components of the column agree. -/
structure Failure (a b c s h w t y : ℝ) (same : Bool) : Prop where
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  hs : 0 ≤ s
  hh : 0 ≤ h
  hw : 0 ≤ w
  unit : a ^ 2 + b ^ 2 = 1
  cs : c ^ 2 + s ^ 2 = 1
  hi : h ≤ 1
  width : 1 ≤ (a * s) ^ 2 + w ^ 2
  width' : b * (1414 / 1000 - 415 / 1000 * h ^ 2) - a * c * h ≤ w
  ht : 1 / 5 ≤ t
  ht' : t ≤ 1 / 2
  wall : t ≤ 1 - (a * s + w) / 2
  hy : 37 / 100 ≤ y
  hy' : y ≤ 3 / 5
  miss : (1414 / 1000 - 415 / 1000 * h ^ 2 - s * (1 - h ^ 2)) / 2 <
    a * (3 / 5 - y) + (if same then b * (t - 1 / 10) else -(b / 10))

/-- Bounds on the selected projection and on the sum of squares of the
other two. The large first component has a separate wall estimate. -/
structure Safe (X Y c t y : ℝ) (same : Bool) : Prop where
  face : X * t + Y * y + 13 / 100 * c ≤ 1 / 2 ∨ (96 / 100 ≤ X ∧ y ≤ 46 / 100)
  rest : (1 - X ^ 2) * t ^ 2 + (1 - Y ^ 2) * y ^ 2 + (13 / 100) ^ 2 +
    26 / 100 * c * (X * t + Y * y) + (if same then -(2 * X * Y * t * y) else 2 * X * Y * t * y)
      ≤ 1 / 4

namespace Box

def contains (q : Box) (b c h : ℝ) : Prop :=
  (q.bL : ℝ) ≤ b ∧ b ≤ q.bU ∧ (q.cL : ℝ) ≤ c ∧ c ≤ q.cU ∧ (q.hL : ℝ) ≤ h ∧ h ≤ q.hU

theorem split {q : Box} {b c h : ℝ} (hq : q.contains b c h) (i : Char) :
    (q.lower i).contains b c h ∨ (q.upper i).contains b c h := by
  unfold contains at hq ⊢
  unfold lower upper
  split_ifs
  · rcases le_total b (frac ((q.b₀ + q.b₁) / 2) : ℝ) with l | r
    · exact .inl ⟨hq.1, l, hq.2.2⟩
    · exact .inr ⟨r, hq.2⟩
  · rcases le_total c (frac ((q.c₀ + q.c₁) / 2) : ℝ) with l | r
    · exact .inl ⟨hq.1, hq.2.1, hq.2.2.1, l, hq.2.2.2.2⟩
    · exact .inr ⟨hq.1, hq.2.1, r, hq.2.2.2⟩
  · rcases le_total h (frac ((q.h₀ + q.h₁) / 2) : ℝ) with l | r
    · exact .inl ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, l⟩
    · exact .inr ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, r, hq.2.2.2.2.2⟩

structure Bounds (q : Box) (a b c s h : ℝ) : Prop where
  a₀ : 0 ≤ (q.aL : ℝ)
  b₀ : 0 ≤ (q.bL : ℝ)
  s₀ : 0 ≤ (q.sL : ℝ)
  h₀ : 0 ≤ (q.hL : ℝ)
  a₁ : 0 < (q.aU : ℝ)
  al : (q.aL : ℝ) ≤ a
  au : a ≤ q.aU
  bl : (q.bL : ℝ) ≤ b
  bu : b ≤ q.bU
  cu : c ≤ q.cU
  sl : (q.sL : ℝ) ≤ s
  su : s ≤ q.sU
  hl : (q.hL : ℝ) ≤ h
  hu : h ≤ q.hU
  res : q.residual = 0 ∨ q.residual ^ 2 + q.xU ^ 2 ≤ 1

variable {q : Box} {a b c s h w t y : ℝ} {same : Bool}

theorem bounds (f : Failure a b c s h w t y same) (hq : q.contains b c h)
    (v : q.valid = true) : Bounds q a b c s h := by
  obtain ⟨ha, ha', hs, hs', r⟩ := of_decide_eq_true v
  obtain ⟨bl, bu, cl, cu, hl, hu⟩ := hq
  have nonneg (n : ℕ) : 0 ≤ (frac n : ℝ) := by unfold frac; push_cast; positivity
  have ap : 0 < (q.aU : ℝ) := by unfold aU frac scale; push_cast; positivity
  refine ⟨nonneg _, nonneg _, nonneg _, nonneg _, ap, ?_, ?_, bl, bu, cu, ?_, ?_, hl, hu, r⟩
  · have hh : (q.aL : ℝ) ^ 2 + (q.bU : ℝ) ^ 2 ≤ 1 := by exact_mod_cast ha
    exact (sq_le_sq₀ (show 0 ≤ (q.aL : ℝ) from nonneg _) f.ha).mp (by
      linarith only [hh, pow_le_pow_left₀ f.hb bu 2, f.unit])
  · have hh : 1 ≤ (q.aU : ℝ) ^ 2 + (q.bL : ℝ) ^ 2 := by exact_mod_cast ha'
    exact (sq_le_sq₀ f.ha ap.le).mp (by
      linarith only [hh, pow_le_pow_left₀ (show 0 ≤ (q.bL : ℝ) from nonneg _) bl 2, f.unit])
  · have hh : (q.sL : ℝ) ^ 2 + (q.cU : ℝ) ^ 2 ≤ 1 := by exact_mod_cast hs
    exact (sq_le_sq₀ (show 0 ≤ (q.sL : ℝ) from nonneg _) f.hs).mp (by
      linarith only [hh, pow_le_pow_left₀ f.hc cu 2, f.cs])
  · have hh : 1 ≤ (q.sU : ℝ) ^ 2 + (q.cL : ℝ) ^ 2 := by exact_mod_cast hs'
    exact (sq_le_sq₀ f.hs (show 0 ≤ (q.sU : ℝ) from nonneg _)).mp (by
      linarith only [hh, pow_le_pow_left₀ (show 0 ≤ (q.cL : ℝ) from nonneg _) cl 2, f.cs])

namespace Bounds
variable (e : Bounds q a b c s h)
include e

theorem low : 0 ≤ (q.xL : ℝ) ∧ 0 ≤ (q.yL : ℝ) := by
  simp only [xL, yL, Rat.cast_mul]
  exact ⟨mul_nonneg e.a₀ e.s₀, mul_nonneg e.b₀ e.s₀⟩

theorem x : (q.xL : ℝ) ≤ a * s ∧ a * s ≤ q.xU := by
  simp only [xL, xU, Rat.cast_mul]
  have ha := e.a₀.trans e.al
  have hs := e.s₀.trans e.sl
  exact ⟨mul_le_mul e.al e.sl e.s₀ ha, mul_le_mul e.au e.su hs e.a₁.le⟩

theorem ybounds : (q.yL : ℝ) ≤ b * s ∧ b * s ≤ q.yU := by
  simp only [yL, yU, Rat.cast_mul]
  have hb := e.b₀.trans e.bl
  have hs := e.s₀.trans e.sl
  exact ⟨mul_le_mul e.bl e.sl e.s₀ hb, mul_le_mul e.bu e.su hs (hb.trans e.bu)⟩

theorem time (f : Failure a b c s h w t y same) : t ≤ (q.limit : ℝ) := by
  have hr : (q.residual : ℝ) ≤ w := by
    rcases e.res with hr | hr
    · simpa [hr] using f.hw
    · have hh : (q.residual : ℝ) ^ 2 + (q.xU : ℝ) ^ 2 ≤ 1 := by exact_mod_cast hr
      have hsq := pow_le_pow_left₀ (mul_nonneg f.ha f.hs) e.x.2 2
      nlinarith only [hh, hsq, f.width, f.hw, sq_nonneg ((q.residual : ℝ) - w)]
  have h₀ : 0 ≤ 1414 / 1000 - 415 / 1000 * h ^ 2 := by
    linarith only [pow_le_pow_left₀ f.hh f.hi 2]
  have hx : (span q.hU : ℝ) ≤ 1414 / 1000 - 415 / 1000 * h ^ 2 := by
    unfold span
    push_cast
    linarith only [pow_le_pow_left₀ f.hh e.hu 2]
  have hb := mul_le_mul hx e.bl e.b₀ h₀
  have hg : a * c * h ≤ (q.aU : ℝ) * q.cU * q.hU := by
    exact mul_le_mul (mul_le_mul e.au e.cu f.hc e.a₁.le) e.hu f.hh
      (mul_nonneg e.a₁.le (f.hc.trans e.cu))
  have hm : max (q.residual : ℝ) (q.bL * (span q.hU : ℝ) - q.aU * q.cU * q.hU) ≤ w :=
    max_le hr (by linarith only [f.width', hb, hg])
  unfold limit
  push_cast
  exact le_min f.ht' (by linarith only [e.x.1, hm, f.wall])

theorem threshold_le (f : Failure a b c s h w t y same) :
    (q.threshold : ℝ) ≤ (1414 / 1000 - 415 / 1000 * h ^ 2 - s * (1 - h ^ 2)) / 2 := by
  have hu := mul_le_mul_of_nonneg_right e.su (show 0 ≤ 1 - h ^ 2 by
    linarith only [pow_le_pow_left₀ f.hh f.hi 2])
  unfold threshold atHeight span
  push_cast
  rcases le_total (415 / 1000 : ℝ) (q.sU : ℝ) with he | he
  · apply le_trans (min_le_left ..)
    linarith only [hu, mul_nonneg (sub_nonneg.mpr he)
      (sub_nonneg.mpr (pow_le_pow_left₀ e.h₀ e.hl 2))]
  · apply le_trans (min_le_right ..)
    linarith only [hu, mul_nonneg (sub_nonneg.mpr he)
      (sub_nonneg.mpr (pow_le_pow_left₀ f.hh e.hu 2))]

end Bounds
end Box
end SquarePacking.CubePacking.Seventeen.Orientation
