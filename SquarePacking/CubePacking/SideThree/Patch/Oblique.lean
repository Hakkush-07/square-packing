module

public import SquarePacking.CubePacking.SideThree.Patch.Oblique.Estimate
public import SquarePacking.CubePacking.SideThree.Patch.Signed

/-! # The one-small-coordinate case of the corner patch -/

-- The external check is an explicit hypothesis with no global instance.
set_option linter.concreteInstances false

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Seventeen.Patch

open TwentyTwo Nineteen

namespace Oblique
variable {R : Mat} {u h z : ℝ}

private theorem contradiction [Certificate] (hr : IsFrame R) (ha : 0 < R 2 0) (hb : 0 < R 2 1)
    (hc : 0 ≤ R 2 2) (hu : |u| ≤ margin R 0) (hh : 0 ≤ h) (hm : h ≤ margin R 1)
    (hj : 1 / 2 < slab R u h z 0)
    (hk : 1 / 2 < -slab R u (h - 11 / 40) (z - 31 / 40) 1) : False := by
  have h₁ := mul_lt_mul_of_pos_left hj hb
  have h₂ := mul_lt_mul_of_pos_left hk ha
  have h₃ : (R 2 1 * R 0 0 - R 2 0 * R 0 1) * u ≤ |R 1 2| * margin R 0 := by
    apply (le_abs_self _).trans
    rw [abs_mul, hr.minor (t := 1) (m := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  unfold slab at h₁ h₂
  linarith only [h₁, h₂, h₃, estimate hr ha hb hc hh hm]

private theorem signed_contradiction [Certificate] (hr : IsFrame R)
    (hu : |u| ≤ margin R 0) (hh : 0 ≤ h) (hm : h ≤ margin R 1)
    {j k : TwentyTwo.Axis} (hne : j ≠ k) {e f : ℝ} (he : |e| = 1) (hf : |f| = 1)
    (ha : 0 < e * R 2 j) (hb : 0 < f * R 2 k)
    (hj : 1 / 2 < e * slab R u h z j) (hk : 1 / 2 < -(f * slab R u (h - 11 / 40) (z - 31 / 40) k)) :
    False := by
  obtain ⟨l, hkl, hlj⟩ := remaining_axis hne
  obtain ⟨g, hg, hc⟩ : ∃ g : ℝ, |g| = 1 ∧ 0 ≤ g * R 2 l := by
    rcases le_total 0 (R 2 l) with hp | hp
    · exact ⟨1, by norm_num, by simpa⟩
    · exact ⟨-1, by norm_num, by simpa⟩
  have m (i : TwentyTwo.Axis) : margin (signed R j k l e f g) i = margin R i := by
    rw [margin, margin, signed_width i hne hkl hlj he hf hg]
  apply contradiction (signed_frame hr hne hkl hlj he hf hg) ha hb hc
    (u := u) (z := z) (by rwa [m]) hh (by rwa [m])
  · simpa [slab, signed, mul_add, mul_assoc] using hj
  · simpa [slab, signed, mul_add, mul_assoc] using hk

theorem hit [Certificate] (hr : IsFrame R) (hu : |u| ≤ margin R 0) (hh : 0 ≤ h)
    (hm : h ≤ margin R 1) (hz : 0 ≤ z) (hz' : z ≤ 1 / 2) (hn : ¬Inside R u h z) :
    Inside R u (h - 11 / 40) (z - 31 / 40) := by
  have hd := inside_inner hr hu (show |h| ≤ margin R 1 by rwa [abs_of_nonneg hh])
    (show |(0 : ℝ)| ≤ margin R 2 by simpa using hr.margin_nonneg 2)
  have hd' : Inside R u (h - 11 / 40) 0 := by
    apply inside_disk_393 hr hu
    linarith only [sq_within (x := h - 11 / 40) (r := 11 / 40)
      (by linarith) (by linarith only [hm, (margin_bounds hr 1).2])]
  by_contra ht
  obtain ⟨j, hj⟩ : ∃ j, 1 / 2 < |slab R u h z j| := by simpa [Inside, slab] using hn
  obtain ⟨k, hk⟩ : ∃ k, 1 / 2 < |slab R u (h - 11 / 40) (z - 31 / 40) k| := by
    simpa [Inside, slab] using ht
  obtain ⟨e, he, a⟩ := signed_miss hj
  obtain ⟨t, ht, b⟩ := signed_miss hk
  have ha : 0 < e * R 2 j := by
    have d := le_abs_self (e * slab R u h 0 j)
    rw [abs_mul, he, one_mul] at d
    have d' := d.trans (hd j)
    by_contra! h
    unfold slab at d' a
    linarith only [d', a, mul_nonpos_of_nonpos_of_nonneg h hz]
  have hb : 0 < (-t) * R 2 k := by
    have d := le_abs_self (t * slab R u (h - 11 / 40) 0 k)
    rw [abs_mul, ht, one_mul] at d
    have d' := d.trans (hd' k)
    by_contra! h
    unfold slab at d' b
    linarith only [d', b, mul_nonpos_of_nonpos_of_nonneg h
      (show 0 ≤ 31 / 40 - z by linarith)]
  have ne : j ≠ k := by
    rintro rfl
    have et : e = -t := by
      apply mul_right_cancel₀ (right_ne_zero_of_mul ha.ne')
      rw [← abs_of_pos ha, ← abs_of_pos hb, abs_mul, abs_mul, he, abs_neg, ht]
    have gap := slab_gap hr (u := u) (v := h) (w := z) (v' := h - 11 / 40) (w' := z - 31 / 40) j
      (by ring_nf; norm_num)
    have d := le_abs_self (e * (slab R u h z j - slab R u (h - 11 / 40) (z - 31 / 40) j))
    rw [abs_mul, he, one_mul] at d
    rw [et] at d a
    linarith only [a, b, d.trans gap]
  exact signed_contradiction hr hu hh hm ne he (by rwa [abs_neg]) ha hb a
    (by simpa only [neg_mul, neg_neg] using b)

end Oblique

theorem oblique [Oblique.Certificate] : ObliqueTest := by
  intro R x y z w hx hy hz
  have h := Oblique.hit w.frame (half_offset w.frame (by linarith) w.wallX)
    (sub_nonneg.mpr hy) (by linarith only [w.wallY]) (by linarith only [w.lowZ]) hz.le w.missZ
  rwa [show y - 1 / 2 - 11 / 40 = y - 31 / 40 by ring] at h

end SquarePacking.CubePacking.Seventeen.Patch
