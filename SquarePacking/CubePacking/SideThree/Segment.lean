module

public import SquarePacking.CubePacking.SideThree.Corner

/-! # A common parameter for the four segments in the central case

For the face points L± and edge points V±, use 5/8 of L and 3/8 of V.
Three quadratic estimates suffice for the squared distance to the tile centre.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Seventeen

open TwentyTwo

private theorem large_axis {x m : ℝ} (hx : 1 / 4 ≤ x) (hm : 0 ≤ m)
    (hu : m ≤ 1 / 2 - x) (h : m ≤ (1 / 2 - x) ^ 2 + 2 * m ^ 2) :
    m ≤ 3 / 10 * (1 / 2 - x) := by
  let u := 1 / 2 - x
  have h₁ : 0 ≤ u := hm.trans hu
  have h₂ : u ≤ 1 / 4 := by dsimp [u]; linarith
  by_contra! hn
  change 3 / 10 * u < m at hn
  change m ≤ u ^ 2 + 2 * m ^ 2 at h
  have e := mul_nonneg (sub_nonneg.mpr hn.le) (show 0 ≤ 1 - 2 * (m + 3 / 10 * u) - 1 / 4 by
    change m ≤ u at hu
    linarith)
  nlinarith only [e, h, hn, h₁, mul_nonneg h₁ (sub_nonneg.mpr h₂)]

theorem segment_bound {x p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpx : p ≤ x) (hqx : q ≤ x)
    (hxp : x + p ≤ 1 / 2) (hxq : x + q ≤ 1 / 2)
    (hl : p ≤ x ^ 2 + p ^ 2 + q ^ 2)
    (he : p ≤ (1 / 2 - x) ^ 2 + p ^ 2 + q ^ 2)
    (hf : q ≤ (1 / 2 - x) ^ 2 + p ^ 2 + q ^ 2) :
    (x - 3 / 16) ^ 2 + (p + 5 / 16) ^ 2 + (q + 3 / 16) ^ 2 ≤ 1 / 4 := by
  have hx := hp.trans hpx
  rcases le_total x (3 / 20) with hs | hs
  · have hh := pow_le_pow_left₀ hx hs 2
    have hq' := pow_le_pow_left₀ hq hqx 2
    have hh' : p ≤ 1 / 20 := by
      by_contra! hn
      nlinarith only [hl, hh, hq', hn,
        mul_nonneg (sub_nonneg.mpr hn.le) (sub_nonneg.mpr (hpx.trans hs))]
    nlinarith only [hqx, hh, hq', hh', pow_le_pow_left₀ hp hh' 2]
  rcases le_total x (1 / 4) with ht | ht
  · let t := x ^ 2 + p ^ 2 + q ^ 2
    let u := 3 / 10 * x + 1 / 200
    have ht' : t ≤ 3 / 16 := by
      dsimp [t]
      nlinarith only [pow_le_pow_left₀ hx ht 2, pow_le_pow_left₀ hp hpx 2,
        pow_le_pow_left₀ hq hqx 2]
    have hu : t ≤ u := by
      by_contra! hn
      have h₁ : q ≤ t + 1 / 4 - x := by dsimp [t]; linarith
      have h₂ : 0 ≤ 1 - (2 * t + 2 * u + 1 / 2 - 2 * x) := by dsimp [u]; linarith
      have h₃ : x ^ 2 + u ^ 2 + (u + 1 / 4 - x) ^ 2 < u := by
        dsimp [u]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht), hs, ht]
      have h₄ : t ≤ x ^ 2 + t ^ 2 + (t + 1 / 4 - x) ^ 2 := by
        have hp' := pow_le_pow_left₀ hp (show p ≤ t from hl) 2
        exact add_le_add (add_le_add le_rfl hp') (pow_le_pow_left₀ hq h₁ 2)
      nlinarith only [h₃, h₄, mul_nonneg (sub_nonneg.mpr hn.le) h₂]
    dsimp [t, u] at hu
    nlinarith only [hu, hl, hf, hs]
  have hh : p ≤ 3 / 10 * (1 / 2 - x) ∧ q ≤ 3 / 10 * (1 / 2 - x) := by
    rcases le_total p q with h | h
    · have hq' := large_axis ht hq (by linarith) (by nlinarith only [hf, pow_le_pow_left₀ hp h 2])
      exact ⟨h.trans hq', hq'⟩
    · have hp' := large_axis ht hp (by linarith) (by nlinarith only [he, pow_le_pow_left₀ hq h 2])
      exact ⟨hp', h.trans hp'⟩
  have hu : x ≤ 1 / 2 := by linarith
  nlinarith only [hh.1, hh.2, pow_le_pow_left₀ hp hh.1 2, pow_le_pow_left₀ hq hh.2 2,
    mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu), ht, hu]

end SquarePacking.CubePacking.Seventeen
