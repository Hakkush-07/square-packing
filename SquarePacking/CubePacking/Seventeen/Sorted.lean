module

public import SquarePacking.CubePacking.Seventeen.Shifted
public import SquarePacking.CubePacking.NineteenSections

/-! # A face centre or a shifted mark

Sort and reflect the centre coordinates x ≥ y ≥ z ≥ 0. The only orientation
test left in this step is the small box of Section 4 of the nineteen-cube note.
The central case follows from a direct inequality in y and z.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Seventeen

open TwentyTwo Nineteen

structure Ordered (R : Mat) (x y z : ℝ) : Prop where
  frame : IsFrame R
  pos : 0 ≤ z
  zy : z ≤ y
  yx : y ≤ x
  wallX : x ≤ 1 / 2 + margin R 0
  wallY : y ≤ 1 / 2 + margin R 1
  wallZ : z ≤ 1 / 2 + margin R 2

def ShiftHit (R : Mat) (x y z : ℝ) :=
  Inside R (x - 3 / 5) (y - 3 / 5) (z - 1 / 2) ∨
  Inside R (x - 3 / 5) (y - 3 / 5) (z + 1 / 2)

def LightHit (R : Mat) (x y z : ℝ) := Inside R (x - 1 / 2) y z ∨ ShiftHit R x y z

/-- The remaining orientation box in the light-mark proof. -/
def OrientationTest : Prop :=
  ∀ (R : Mat) (x y z : ℝ), Ordered R x y z → 7 / 10 ≤ x →
    37 / 100 ≤ y → y ≤ 3 / 5 → z ≤ 13 / 100 → LightHit R x y z

theorem margin_tenth {R : Mat} (hr : IsFrame R) (i : Axis) : 1 / 10 ≤ margin R i := by
  have hs := hr.row_sq i
  rw [Fin.sum_univ_three] at hs
  unfold margin width
  rw [Fin.sum_univ_three]
  nlinarith only [hs, sq_abs (R i 0), sq_abs (R i 1), sq_abs (R i 2),
    sq_nonneg (|R i 0| - 3 / 5), sq_nonneg (|R i 1| - 3 / 5), sq_nonneg (|R i 2| - 3 / 5)]

theorem offset_six {R : Mat} (hr : IsFrame R) {i : Axis} {x : ℝ}
    (hx : 1 / 2 ≤ x) (hw : x ≤ 1 / 2 + margin R i) : |x - 3 / 5| ≤ margin R i := by
  rw [abs_le]
  constructor <;> linarith only [hw, hx, margin_tenth hr i]

theorem sq_within {x r : ℝ} (lower : -r ≤ x) (upper : x ≤ r) : x ^ 2 ≤ r ^ 2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr lower) (sub_nonneg.mpr upper)]

namespace Ordered
variable {R : Mat} {x y z : ℝ} (o : Ordered R x y z)
include o

theorem high (hz : 1 / 2 ≤ z) : ShiftHit R x y z := by
  have hx := (hz.trans o.zy).trans o.yx
  exact .inl (inside_inner o.frame (offset_six o.frame hx o.wallX)
    (offset_six o.frame (hz.trans o.zy) o.wallY)
    (by rw [abs_of_nonneg (sub_nonneg.mpr hz)]; linarith only [o.wallZ]))

theorem chord (hz : z ≤ 1 / 2)
    (hd : (x - 3 / 5) ^ 2 + (y - 3 / 5) ^ 2 ≤ (207 / 1000 : ℝ) ^ 2) :
    ShiftHit R x y z := by
  have h := chord_hits_207 o.frame hd (t := z + 1 / 2) (by linarith [o.pos]) (by linarith)
  rw [show z + 1 / 2 - 1 = z - 1 / 2 by ring] at h
  exact h.symm

theorem far (hy : 3 / 5 ≤ y) (hz : z ≤ 1 / 2) : ShiftHit R x y z := by
  have h := shifted_chord_hits o.frame (u := x - 3 / 5) (v := y - 3 / 5) (t := z + 1 / 2)
    (by rw [abs_of_nonneg (sub_nonneg.mpr (hy.trans o.yx))]; linarith [o.wallX])
    (by rw [abs_of_nonneg (sub_nonneg.mpr hy)]; linarith [o.wallY])
    (by linarith [o.pos]) (by linarith)
  rw [show z + 1 / 2 - 1 = z - 1 / 2 by ring] at h
  exact h.symm

theorem inner_bounds (hx : x ≤ 1 / 2) (hm : ¬Inside R (x - 1 / 2) y z) :
    1 / 3 < y ∧ y - 2 * y ^ 2 < z ^ 2 := by
  have hh : x < x ^ 2 + y ^ 2 + z ^ 2 := by
    by_contra! hn
    exact hm (inside_ball o.frame (by linarith only [hn]))
  have hg : y - 2 * y ^ 2 < z ^ 2 := by
    nlinarith only [hh, mul_nonneg (sub_nonneg.mpr o.yx)
      (show 0 ≤ 1 - x - y by linarith [o.yx])]
  have hy := o.pos.trans o.zy
  refine ⟨?_, hg⟩
  by_contra! hb
  nlinarith only [hg, pow_le_pow_left₀ o.pos o.zy 2, mul_nonneg hy (sub_nonneg.mpr hb)]

theorem inner_light (hx : x ≤ 1 / 2) : LightHit R x y z := by
  apply or_iff_not_imp_left.mpr
  intro hm
  obtain ⟨hy, hg⟩ := o.inner_bounds hx hm
  rcases le_total (46 / 100) y with ha | ha
  · apply o.chord ((o.zy.trans o.yx).trans hx)
    have h (t : ℝ) (lo : 46 / 100 ≤ t) (hi : t ≤ 1 / 2) :
        (t - 3 / 5) ^ 2 ≤ (14 / 100 : ℝ) ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ 74 / 100 - t by linarith)]
    linarith only [h x (ha.trans o.yx) hx, h y ha (o.yx.trans hx)]
  have hz : 19 / 100 ≤ z := by
    by_contra! hn
    nlinarith only [hg, mul_nonneg (sub_nonneg.mpr hy.le) (sub_nonneg.mpr ha),
      pow_le_pow_left₀ o.pos hn.le 2, ha]
  have h (t : ℝ) (lo : 1 / 3 ≤ t) (hi : t ≤ 1 / 2) :
      (t - 3 / 5) ^ 2 ≤ (4 / 15 : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ 13 / 15 - t by linarith)]
  apply Or.inl
  apply inside_ball o.frame
  nlinarith only [h x (hy.le.trans o.yx) hx, h y hy.le (o.yx.trans hx),
    mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 81 / 100 - z by linarith [o.zy])]

theorem miss_disk (hx : 1 / 2 ≤ x) (hm : ¬Inside R (x - 1 / 2) y z) :
    (393 / 1000 : ℝ) ^ 2 < y ^ 2 + z ^ 2 := by
  by_contra! hn
  apply hm
  apply inside_disk_393 o.frame _ hn
  rw [abs_of_nonneg (sub_nonneg.mpr hx)]
  linarith only [o.wallX]

theorem enlarged (hx : 1 / 2 ≤ x)
    (hd : (y - 3 / 5) ^ 2 + (z - 1 / 2) ^ 2 ≤ (437 / 1000 : ℝ) ^ 2) :
    ShiftHit R x y z := by
  apply Or.inl
  apply inside_disk_437 o.frame _ hd
  rw [abs_le]
  constructor
  · linarith only [hx, le_max_left (1 / 10 : ℝ) (margin R 0 - 1 / 10)]
  · linarith only [o.wallX, le_max_right (1 / 10 : ℝ) (margin R 0 - 1 / 10)]

theorem outer_light (test : OrientationTest) (hx : 1 / 2 ≤ x) (hz : z ≤ 1 / 2) :
    LightHit R x y z := by
  apply or_iff_not_imp_left.mpr
  intro hm
  have hd := o.miss_disk hx hm
  have hy := o.pos.trans o.zy
  rcases le_total (3 / 5) y with hb | hb
  · exact o.far hb hz
  rcases le_total y (3 / 10) with hc | hc
  · have hy' : 277 / 1000 ≤ y := by
      by_contra! hn
      nlinarith only [hd, pow_le_pow_left₀ hy hn.le 2, pow_le_pow_left₀ o.pos o.zy 2]
    have hz' : 1 / 4 ≤ z := by
      by_contra! hn
      nlinarith only [hd, pow_le_pow_left₀ hy hc 2, pow_le_pow_left₀ o.pos hn.le 2]
    apply o.enlarged hx
    linarith only [sq_within (x := y - 3 / 5) (r := 323 / 1000) (by linarith) (by linarith),
      sq_within (x := z - 1 / 2) (r := 1 / 4) (by linarith) (by linarith)]
  rcases le_total y (37 / 100) with he | he
  · let d := 1 / 4 - 12 / 7 * (y - 3 / 10)
    have quad := mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr he)
    have hz' : d ≤ z := by
      by_contra! hn
      have hp := pow_le_pow_left₀ o.pos hn.le 2
      dsimp only [d] at hp
      nlinarith only [hd, hp, quad, he]
    apply o.enlarged hx
    have hp := pow_le_pow_left₀ (sub_nonneg.mpr hz) (sub_le_sub_left hz' (1 / 2)) 2
    dsimp only [d] at hp
    nlinarith only [hp, quad, he]
  rcases le_total (13 / 100) z with hf | hf
  · apply o.enlarged hx
    linarith only [sq_within (x := y - 3 / 5) (r := 23 / 100) (by linarith) (by linarith),
      sq_within (x := z - 1 / 2) (r := 37 / 100) (by linarith) (by linarith)]
  rcases le_total (7 / 10) x with hg | hg
  · exact (test R x y z o hg he hb hf).resolve_left hm
  rcases le_total y (43 / 100) with hh | hh
  · apply (hm (inside_ball o.frame ?_)).elim
    linarith only [sq_within (x := x - 1 / 2) (r := 1 / 5) (by linarith) (by linarith),
      pow_le_pow_left₀ hy hh 2, pow_le_pow_left₀ o.pos hf 2]
  apply o.chord hz
  linarith only [sq_within (x := x - 3 / 5) (r := 1 / 10) (by linarith) (by linarith),
    sq_within (x := y - 3 / 5) (r := 17 / 100) (by linarith) (by linarith)]

end Ordered
end SquarePacking.CubePacking.Seventeen
