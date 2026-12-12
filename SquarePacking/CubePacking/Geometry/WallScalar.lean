module

public import SquarePacking.CubePacking.Geometry.Frame

/-! # Scalar estimates for the four-point wall section -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.TwentyTwo

def rootTwo : ℝ := Real.sqrt 2
def halfDiagonal : ℝ := rootTwo / 2

theorem root_sq : rootTwo ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem root_pos : 0 < rootTwo := Real.sqrt_pos.mpr (by norm_num)
theorem root_bounds : 1 ≤ rootTwo ∧ rootTwo ≤ 3 / 2 ∧ 55 ≤ 39 * rootTwo := by
  have hp := root_pos
  have hs := root_sq
  constructor
  · by_contra! hh
    nlinarith only [mul_self_le_mul_self hp.le hh.le, hs]
  constructor
  · nlinarith [sq_nonneg (rootTwo - 3 / 2)]
  · by_contra! hh
    nlinarith only [mul_self_le_mul_self (by linarith only [hp] : 0 ≤ 39 * rootTwo) hh.le, hs]

theorem half_pos : 0 < halfDiagonal := div_pos root_pos (by norm_num)
theorem half_sq : halfDiagonal ^ 2 = 1 / 2 := by unfold halfDiagonal; nlinarith only [root_sq]

private theorem unit_pair_bounds {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x ^ 2 + y ^ 2 = 1) :
    x ≤ 1 ∧ y ≤ 1 ∧ x * y ≤ 1 / 2 ∧ x + y ≤ rootTwo := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith only [hs, sq_nonneg y, sq_nonneg (x - 1)]
  · nlinarith only [hs, sq_nonneg x, sq_nonneg (y - 1)]
  · nlinarith only [hs, sq_nonneg (x - y)]
  · apply (sq_le_sq₀ (add_nonneg hx hy) root_pos.le).mp
    nlinarith only [hs, root_sq, sq_nonneg (x - y)]

private theorem tangential {C : ℝ} (hC : C ∈ Set.Icc (1 : ℝ) (3 / 2))
    {X Y s ρ : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hxy : X ^ 2 + Y ^ 2 = 1)
    (hs : s ≤ 1) (hp : 0 ≤ ρ) :
    2 - max 0 (C * s - 1) * min ρ (1 / 2) ≤
      ρ * X + Y + |ρ * Y - X| + (X + Y) - C * s * X * Y := by
  let δ := max 0 (C * s - 1)
  have hd : 0 ≤ δ := le_max_left _ _
  have hd1 : C * s ≤ 1 + δ := by dsimp [δ]; linarith only [le_max_right 0 (C * s - 1)]
  obtain ⟨_, hy1, hhalf, he⟩ := unit_pair_bounds hx hy hxy
  have hprod := mul_nonneg hx hy
  have hs1 : C * s ≤ C := by simpa using mul_le_mul_of_nonneg_left hs (zero_le_one.trans hC.1)
  have h0 : 2 ≤ 2 * (X + Y) - C * s * X * Y := by
    have he1 : (3 / 2 : ℝ) * (X + Y + 1) ≤ 4 := by linarith only [he, root_bounds.2.1]
    have hz := mul_nonneg (sub_nonneg.mpr he1) hprod
    have heq : (X + Y - 1) * (X + Y + 1) = 2 * X * Y := by nlinarith only [hxy]
    have hle : 3 / 2 * (X * Y) ≤ 2 * (X + Y - 1) := by
      apply le_of_mul_le_mul_right (a := X + Y + 1) _ (by positivity)
      nlinarith only [hz, heq]
    nlinarith only [hle, mul_le_mul_of_nonneg_right (hs1.trans hC.2) hprod]
  have hdmin : 0 ≤ δ * min ρ (1 / 2) := mul_nonneg hd (le_min hp (by norm_num))
  change 2 - δ * min ρ (1 / 2) ≤ _
  by_cases hor : Y ≤ X
  · nlinarith only [h0, hdmin, mul_nonneg hp (sub_nonneg.mpr hor), neg_abs_le (ρ * Y - X)]
  have hypos : 0 < Y := lt_of_le_of_lt hx (lt_of_not_ge hor)
  -- The two linear expressions in the absolute value agree at this breakpoint.
  let r := X / Y
  have hr : r * Y = X := div_mul_cancel₀ _ hypos.ne'
  have hr0 : 0 ≤ r := div_nonneg hx hy
  have hrxy : X * Y ≤ r := by
    nlinarith only [mul_nonneg hr0 (sub_nonneg.mpr hy1), mul_nonneg hx (sub_nonneg.mpr hy1), hr]
  let g := fun t : ℝ => t * X + Y + |t * Y - X| + (X + Y) - C * s * X * Y
  have gr : 2 - δ * (X * Y) ≤ g r := by
    dsimp [g]
    rw [hr, sub_self, abs_zero]
    have heq : (r * X + Y) * Y = 1 := by nlinarith only [congrArg (fun z : ℝ => X * z) hr, hxy]
    have hb : 2 + X * Y ≤ r * X + Y + (X + Y) := by
      apply le_of_mul_le_mul_right (a := Y) _ hypos
      nlinarith only [heq, mul_nonneg (mul_nonneg hx hy) (sub_nonneg.mpr hy1), sq_nonneg (1 - Y)]
    nlinarith only [hb, mul_le_mul_of_nonneg_right hd1 hprod]
  have hgr1 : 2 - δ / 2 ≤ g r := by nlinarith only [gr, mul_le_mul_of_nonneg_left hhalf hd]
  have hgr2 : 2 - δ * r ≤ g r := by nlinarith only [gr, mul_le_mul_of_nonneg_left hrxy hd]
  have hbounds : 2 - δ / 2 ≤ g ρ ∧ 2 - δ * ρ ≤ g ρ := by
    by_cases hpr : ρ ≤ r
    · have ht : ρ * Y ≤ X := by simpa only [hr] using mul_le_mul_of_nonneg_right hpr hy
      have hdiff : g ρ - g r = (ρ - r) * (X - Y) := by
        dsimp [g]; rw [abs_of_nonpos (sub_nonpos.mpr ht), hr, sub_self, abs_zero]
        nlinarith only [hr]
      have hg := mul_nonneg (sub_nonneg.mpr hpr) (sub_nonneg.mpr (le_of_not_ge hor))
      refine ⟨by nlinarith only [hgr1, hdiff, hg], ?_⟩
      by_cases hsl : 0 ≤ X - Y + δ
      · dsimp [g]; rw [abs_of_nonpos (sub_nonpos.mpr ht)]
        nlinarith only [h0, mul_nonneg hp hsl]
      · nlinarith only [hgr2, hdiff,
          mul_nonneg (sub_nonneg.mpr hpr) (neg_nonneg.mpr (le_of_not_ge hsl))]
    · have hpr' := le_of_not_ge hpr
      have ht : X ≤ ρ * Y := by simpa only [hr] using mul_le_mul_of_nonneg_right hpr' hy
      have hle : g r ≤ g ρ := by
        dsimp [g]; rw [abs_of_nonneg (sub_nonneg.mpr ht), hr, sub_self, abs_zero]
        nlinarith only [hr, mul_nonneg (sub_nonneg.mpr hpr') (add_nonneg hx hy)]
      refine ⟨hgr1.trans hle, ?_⟩
      nlinarith only [hgr2, hle, mul_le_mul_of_nonneg_left hpr' hd]
  by_cases ht : ρ ≤ 1 / 2
  · simpa only [min_eq_left ht] using hbounds.2
  · rw [min_eq_right (le_of_not_ge ht)]
    change 2 - δ * (1 / 2) ≤ g ρ
    linarith only [hbounds.1]

private theorem loss {C : ℝ} (hC : C ∈ Set.Icc (1 : ℝ) (3 / 2))
    {A B c s : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hab : A ^ 2 + B ^ 2 = 1) (hcs : c ^ 2 + s ^ 2 = 1) :
    max 0 (C * s - 1) * min (A * c) (B / 2) ≤ 9 / 16 * (C - 1) * A * B := by
  let m := min (A * c) (B / 2)
  have hm : 0 ≤ m := le_min (mul_nonneg ha hc) (by positivity)
  have hma : m ≤ A * c := min_le_left ..
  have hmb : m ≤ B / 2 := min_le_right ..
  have hnorm : m ≤ A * B * (1 / 2 + c ^ 2) := by
    apply (sq_le_sq₀ hm (by positivity)).mp
    have h1 := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hm (mul_nonneg ha hc)).mpr hma) (sq_nonneg B)
    have h2 := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hm (by positivity)).mpr hmb) (sq_nonneg A)
    nlinarith only [h1, h2, congrArg (fun z : ℝ => m ^ 2 * z) hab,
      mul_nonneg (sq_nonneg (A * B)) (sq_nonneg (c ^ 2))]
  have hs1 := (unit_pair_bounds hc hs hcs).2.1
  have hr1 := hC.1
  have hδ : max 0 (C * s - 1) ≤ (C - 1) * s ^ 2 := by
    apply max_le (mul_nonneg (sub_nonneg.mpr hr1) (sq_nonneg s))
    have hss : (C - 1) * s ≤ 1 := by
      nlinarith only [hC.2, mul_le_mul_of_nonneg_left hs1 (sub_nonneg.mpr hr1)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hss)]
  have h3 : s ^ 2 * (1 / 2 + c ^ 2) ≤ 9 / 16 := by
    nlinarith only [sq_nonneg (c ^ 2 - 1 / 4), congrArg (fun z : ℝ => (1 / 2 + c ^ 2) * z) hcs]
  have h4 := mul_le_mul hδ hnorm hm (mul_nonneg (sub_nonneg.mpr hr1) (sq_nonneg s))
  nlinarith only [h4, mul_le_mul_of_nonneg_left h3
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hr1) ha) hb)]

/-- The coefficient C is twice the grid spacing. The loss estimate spends
at most 9/16 of C − 1, while the unit circle gives 4(√2 − 1) in total. -/
theorem wall_scalar_of_bounds {C : ℝ} (hC : C ∈ Set.Icc (1 : ℝ) (3 / 2))
    (slack : C + 9 / 16 * (C - 1) ≤ 4 * (rootTwo - 1))
    {A B c s X Y : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ c) (hs : 0 < s)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hab : A ^ 2 + B ^ 2 = 1) (hcs : c ^ 2 + s ^ 2 = 1)
    (hxy : X ^ 2 + Y ^ 2 = 1) :
    2 * s + C * A * B * s ≤ A * (s ^ 2 + 1) + s * (A * c * X + B * Y + |A * c * Y - B * X| +
      B * (X + Y) - C * B * s * X * Y) := by
  have hs1 := (unit_pair_bounds hc hs.le hcs).2.1
  let δ := max 0 (C * s - 1)
  have ht : 2 * B - δ * min (A * c) (B / 2) ≤ A * c * X + B * Y + |A * c * Y - B * X| +
      B * (X + Y) - C * B * s * X * Y := by
    rcases hb.eq_or_lt with hB | hB
    · subst B
      simp only [zero_div, min_eq_right (mul_nonneg ha hc), mul_zero, zero_mul, sub_zero,
        add_zero]
      positivity
    let ρ := A * c / B
    have hρ : ρ * B = A * c := div_mul_cancel₀ _ hB.ne'
    have ht := mul_le_mul_of_nonneg_right
      (tangential hC hx hy hxy hs1 (show 0 ≤ ρ by positivity)) hb
    have he : |ρ * Y - X| * B = |A * c * Y - B * X| := by
      rw [← abs_of_nonneg hb, ← abs_mul, abs_of_nonneg hb]
      congr 1; linear_combination Y * hρ
    have he' : min ρ (1 / 2) * B = min (A * c) (B / 2) := by
      rw [min_mul_of_nonneg _ _ hb, hρ]; congr 1; ring
    dsimp [δ]
    nlinarith only [ht, he, he', congrArg (fun z : ℝ => z * X) hρ,
      congrArg (fun z : ℝ => max 0 (C * s - 1) * z) he']
  have hl := loss hC ha hb hc hs.le hab hcs
  have he := (unit_pair_bounds ha hb hab).2.2.2
  have h1 : 4 * (rootTwo - 1) * A * B ≤ 2 * (A + B - 1) := by
    apply le_of_mul_le_mul_right (a := A + B + 1) _ (by positivity)
    have hh : (rootTwo - 1) * (A + B + 1) ≤ 1 := by
      nlinarith only [root_sq, mul_nonneg (sub_nonneg.mpr root_bounds.1) (sub_nonneg.mpr he)]
    nlinarith only [hab, mul_le_mul_of_nonneg_left hh (mul_nonneg ha hb)]
  have h2 := mul_le_mul_of_nonneg_right slack (mul_nonneg ha hb)
  change δ * _ ≤ _ at hl
  have h3 : 2 + C * A * B ≤
      2 * A + (A * c * X + B * Y + |A * c * Y - B * X| +
        B * (X + Y) - C * B * s * X * Y) := by
    linarith only [ht, hl, h1, h2]
  nlinarith only [mul_le_mul_of_nonneg_right h3 hs.le, mul_nonneg ha (sq_nonneg (s - 1))]

theorem root_slack : rootTwo + 9 / 16 * (rootTwo - 1) ≤ 4 * (rootTwo - 1) := by
  linarith only [root_bounds.2.2]

/-- The wall estimate after resolving the signs of one row, without divisions. -/
theorem wall_scalar {A B c s X Y : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ c) (hs : 0 < s)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hab : A ^ 2 + B ^ 2 = 1) (hcs : c ^ 2 + s ^ 2 = 1)
    (hxy : X ^ 2 + Y ^ 2 = 1) :
    2 * s + rootTwo * A * B * s ≤ A * (s ^ 2 + 1) + s * (A * c * X + B * Y + |A * c * Y - B * X| +
      B * (X + Y) - rootTwo * B * s * X * Y) :=
  wall_scalar_of_bounds ⟨root_bounds.1, root_bounds.2.1⟩ root_slack ha hb hc hs hx hy hab hcs hxy

end SquarePacking.CubePacking.TwentyTwo
