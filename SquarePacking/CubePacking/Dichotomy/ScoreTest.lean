module

public import SquarePacking.CubePacking.Sections.WallScore

/-! # Endpoint tests for the five-sixths boundary score

Doubling the contribution of the cap gives a linear lower bound in the depth of
the cut. The two excluded planar tails admit a linear bound and a quadratic
bound. Either sum of bounds decreases as the cut moves towards the central plane.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.CubePacking

/-- Two sufficient polynomial tests for the score at depth `x` from the top vertex.
The tests are homogeneous after the three direction cosines have been scaled. -/
def ScoreTest (a b c x : ℝ) : Prop :=
  let l := max 0 (b + c - x)
  let u := max 0 (x - a)
  let e := 3 * (1 + 2 * x - (b + c)) - 5 * a
  3 * (l + u) ≤ b * e ∨ 3 * (l ^ 2 + u ^ 2) ≤ 2 * b * c * e

private theorem tail_sums {L U l u : ℝ} (hl : l ≤ L) (hu : u ≤ l) (hs : L + U = l + u) :
    max 0 l + max 0 u ≤ max 0 L + max 0 U ∧
      (max 0 l) ^ 2 + (max 0 u) ^ 2 ≤ (max 0 L) ^ 2 + (max 0 U) ^ 2 := by
  have hU : U ≤ u := by linarith
  have hconv : l ^ 2 + u ^ 2 ≤ L ^ 2 + U ^ 2 := by
    rw [show U = l + u - L by linarith]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ L - u by linarith)]
  rcases le_total l 0 with h | h
  · rw [max_eq_left h, max_eq_left (hu.trans h)]
    simp only [zero_add, zero_pow (by decide : 2 ≠ 0)]
    exact ⟨add_nonneg (le_max_left _ _) (le_max_left _ _),
      add_nonneg (sq_nonneg _) (sq_nonneg _)⟩
  rw [max_eq_right h, max_eq_right (h.trans hl)]
  rcases le_total u 0 with h' | h'
  · rw [max_eq_left h', max_eq_left (hU.trans h')]
    simpa using And.intro hl (pow_le_pow_left₀ h hl 2)
  rw [max_eq_right h']
  rcases le_total 0 U with h'' | h''
  · rw [max_eq_right h'']
    exact ⟨hs.symm.le, hconv⟩
  · rw [max_eq_left h'']
    have hsum : l + u ≤ L := by linarith
    constructor
    · linarith
    · nlinarith [pow_le_pow_left₀ (add_nonneg h h') hsum 2, mul_nonneg h h']

private theorem score_tail_le {a b c x y : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hy : y ≤ x) (hx : x ≤ (a + b + c) / 2) (H : ScoreTest a b c y) :
    5 * a + 3 * (uniformTail b c (b + c - x) + uniformTail b c (x - a)) ≤
      3 * (1 + 2 * x - (b + c)) := by
  have F := uniformTail_bounds hb.le hc.le
  let L := max 0 (b + c - y)
  let U := max 0 (y - a)
  let l := max 0 (b + c - x)
  let u := max 0 (x - a)
  have h := tail_sums (L := b + c - y) (U := y - a) (l := b + c - x) (u := x - a)
    (by linarith) (by linarith) (by ring)
  have hlin (z : ℝ) : uniformTail b c z ≤ max 0 z / b :=
    (F.mono (le_max_right 0 z)).trans (F.linear _ (le_max_left _ _) hb)
  have hquad (z : ℝ) : uniformTail b c z ≤ (max 0 z) ^ 2 / (2 * b * c) :=
    (F.mono (le_max_right 0 z)).trans (F.quadratic _ (le_max_left _ _) hb hc)
  rcases H with h₁ | h₂
  · have ha := add_le_add (hlin (b + c - x)) (hlin (x - a))
    rw [← add_div] at ha
    have ht := ha.trans (div_le_div_of_nonneg_right h.1 hb.le)
    have hh : (L + U) / b ≤ (3 * (1 + 2 * y - (b + c)) - 5 * a) / 3 := by
      apply (div_le_div_iff₀ hb (by norm_num)).mpr
      linarith only [h₁]
    linarith only [ht.trans hh, hy]
  · have hd : 0 < 2 * b * c := by positivity
    have ha := add_le_add (hquad (b + c - x)) (hquad (x - a))
    rw [← add_div] at ha
    have ht := ha.trans (div_le_div_of_nonneg_right h.2 hd.le)
    have hh : (L ^ 2 + U ^ 2) / (2 * b * c) ≤ (3 * (1 + 2 * y - (b + c)) - 5 * a) / 3 := by
      apply (div_le_div_iff₀ hd (by norm_num)).mpr
      linarith only [h₂]
    linarith only [ht.trans hh, hy]

/-- A successful test at any smaller depth certifies the actual boundary score. -/
theorem UnitCube.five_sixths_of_scoreTest (q : UnitCube) {a b c y : ℝ}
    (hrow : q.verticalRow = ![a, b, c]) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : q.center 2 ≤ 1) (hy : y ≤ (a + b + c) / 2 + q.center 2 - 1)
    (H : ScoreTest a b c y) : 5 / 6 ≤ q.boundaryScore := by
  let x := (a + b + c) / 2 + q.center 2 - 1
  have h₀ : q.verticalRow 0 = a := congrFun hrow 0
  have h₁ : q.verticalRow 1 = b := congrFun hrow 1
  have h₂ : q.verticalRow 2 = c := congrFun hrow 2
  have h := score_tail_le hb hc hy (show x ≤ (a + b + c) / 2 by dsimp [x]; linarith) H
  have hband := one_le_band_add_tails a b c x
  have harea := q.section_area_eq 1 (h₀ ▸ ha)
  rw [Fin.sum_univ_three, h₀, h₁, h₂] at harea
  rw [show 1 - q.center 2 + (a + b + c) / 2 = a + b + c - x by dsimp [x]; ring,
    sectionBand_reflect] at harea
  have hvol := q.cap_volume_lower ht (h₀ ▸ ha)
  rw [h₀] at hvol
  rw [inv_mul_eq_div] at harea
  have he := (eq_div_iff ha.ne').mp harea
  apply (mul_le_mul_iff_right₀ ha).mp
  unfold boundaryScore
  simp only [x] at hband he
  linarith only [he, hvol, hband, h]

end SquarePacking.CubePacking
