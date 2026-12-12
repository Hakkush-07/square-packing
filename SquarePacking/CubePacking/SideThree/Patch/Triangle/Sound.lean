module

public import SquarePacking.CubePacking.SideThree.Patch.Triangle.Bounds

/-! # Soundness of the integer triangle test -/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.Patch.Triangle
noncomputable section

def capacity (v w : Vec ℝ) := w.total - (2 - v.norm₁) * |w.dot v|
def area (v a b : Vec ℝ) :=
  a.sq + b.sq - (a.dot v)^2 - (b.dot v)^2 + 2 * |(a.cross b).dot v|

def Good (v w : Vec ℝ) (x y : ℝ) :=
  area v (w.first x) (w.second y) ≤ (1000 * capacity v w)^2

structure Works (v w : Vec ℝ) : Prop where
  pos : 0 < w.a ∧ 0 < w.b ∧ 0 < w.c
  nonneg : 0 ≤ capacity v w
  a : Good v w 740 740
  b : Good v w 740 770
  c : Good v w 786 1000
  d : Good v w 990 1000
  e : Good v w 995 995

namespace Box
variable {q : Box} {v : Vec ℝ} {w : Vec ℤ}

theorem Holds.gap (h : q.Holds v) (hv : v.sq = 1) (w : Vec ℤ) :
    (q.gap w : ℝ) ≤ 2 * H^3 * capacity v w.real := by
  have hs := (h.sphere hv).2.2
  have hm := (h.dot w).scaled.2.2
  have hl : 0 ≤ 4 * H^2 - 2 * H^2 * v.norm₁ := by
    linarith only [mul_le_mul_of_nonneg_left (Vec.unit_bounds hv).2.2.2.2 (sq_nonneg H)]
  have hp := mul_le_mul (sub_le_sub_left hs (4 * H^2)) hm
    (mul_nonneg H_pos.le (abs_nonneg _)) (hl.trans (sub_le_sub_left hs _))
  simp only [Box.gap, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    ← show H = (scale : ℝ) from rfl, Vec.real_total, capacity]
  linarith only [hp]

theorem Holds.upperSq (h : q.Holds v) (a b : Vec ℤ) :
    H^2 * area v a.real b.real ≤ q.upperSq a b := by
  have lower (u : Vec ℤ) : ((q.dot u).small : ℝ)^2 ≤ H^2 * (u.real.dot v)^2 := by
    obtain ⟨hl, hm, _⟩ := (h.dot u).scaled
    simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ hl hm 2
  have hm := (h.dot (a.cross b)).scaled.2.2
  rw [Vec.real_cross] at hm
  simp only [Box.upperSq, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, ← show H = (scale : ℝ) from rfl, Vec.real_sq, area]
  linarith only [lower a, lower b, mul_le_mul_of_nonneg_left hm H_pos.le]

theorem Holds.good (h : q.Holds v) (hv : v.sq = 1) (hg : 0 ≤ q.gap w)
    {x y : ℤ} (he : q.vertex w x y) : Good v w.real x y := by
  have hp : 0 < H := H_pos
  have u := h.upperSq (w.first x) (w.second y)
  rw [Vec.real_first, Vec.real_second] at u
  have g := pow_le_pow_left₀ (show (0 : ℝ) ≤ q.gap w by exact_mod_cast hg) (h.gap hv w) 2
  have t : 4 * H^4 * (q.upperSq (w.first x) (w.second y) : ℝ) ≤
      1000000 * (q.gap w : ℝ)^2 := by
    unfold H
    exact_mod_cast of_decide_eq_true he
  unfold Good
  apply le_of_mul_le_mul_left _ (show 0 < 4 * H^6 by positivity)
  linarith only [t, g, mul_le_mul_of_nonneg_left u (show 0 ≤ 4 * H^4 by positivity)]

theorem Holds.polygon (h : q.Holds v) (hv : v.sq = 1) (he : q.polygon w) :
    Works v w.real := by
  simp only [Box.polygon, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨ha, hb, hc, hg⟩, a⟩, b⟩, c⟩, d⟩, e⟩ := he
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Vec.real]
    exact_mod_cast And.intro ha (And.intro hb hc)
  · have hp := H_pos
    exact nonneg_of_mul_nonneg_right
      ((show (0 : ℝ) ≤ q.gap w by exact_mod_cast hg).trans (h.gap hv w)) (by positivity)
  · simpa using h.good hv hg a
  · simpa using h.good hv hg b
  · simpa using h.good hv hg c
  · simpa using h.good hv hg d
  · simpa using h.good hv hg e

end Box

theorem Covered.sound {q : Box} (hc : Covered q) {v : Vec ℝ} (hv : v.sq = 1)
    (h : q.Holds v) : ∃ w, Works v w := by
  induction hc with
  | leaf q i he =>
    unfold Box.accepts at he
    split at he
    · have := of_decide_eq_true he
      obtain ⟨a, b, _⟩ := h.sphere hv
      exact (this.elim (not_lt.mpr a) (not_lt.mpr b)).elim
    · exact ⟨_, h.polygon hv he⟩
  | split q i _ _ l r => exact (h.split i).elim l r

def opposite (v : Vec ℝ) : Vec ℝ := ⟨-v.a, -v.b, -v.c⟩

theorem opposite_dot (v u : Vec ℝ) : u.dot (opposite v) = -u.dot v := by
  unfold Vec.dot opposite
  ring

theorem opposite_works (v w : Vec ℝ) (h : Works (opposite v) w) : Works v w := by
  have hn : (opposite v).norm₁ = v.norm₁ := by simp [opposite, Vec.norm₁]
  rcases h with ⟨p, l, a, b, c, d, e⟩
  constructor <;> simp only [Good, capacity, area, hn, opposite_dot, abs_neg, neg_sq] at * <;>
    assumption

theorem choose (hc : Covered root) {v : Vec ℝ} (hv : v.sq = 1) :
    ∃ w, Works v w := by
  have half {u : Vec ℝ} (hu : u.sq = 1) (ha : 0 ≤ u.a) : ∃ w, Works u w := by
    obtain ⟨a, b, c, _⟩ := Vec.unit_bounds hu
    apply hc.sound hu
    simp only [Box.Holds, root, Interval.Has, Int.cast_neg, Int.cast_zero,
      ← show H = (scale : ℝ) from rfl]
    have bd {t : ℝ} (ht : |t| ≤ 1) : -H ≤ H * t ∧ H * t ≤ H := by
      rw [← abs_le, abs_mul, abs_of_pos H_pos]
      simpa using mul_le_mul_of_nonneg_left ht H_pos.le
    exact ⟨⟨mul_nonneg H_pos.le ha, (bd a).2⟩, bd b, bd c⟩
  rcases le_total 0 v.a with ha | ha
  · exact half hv ha
  obtain ⟨w, h⟩ := half (u := opposite v) (by simpa [opposite, Vec.sq, Vec.dot] using hv)
    (neg_nonneg.mpr ha)
  exact ⟨w, opposite_works v w h⟩

end

end SquarePacking.CubePacking.Seventeen.Patch.Triangle
