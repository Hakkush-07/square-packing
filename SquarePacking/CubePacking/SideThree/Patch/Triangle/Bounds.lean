module

public import SquarePacking.CubePacking.SideThree.Patch.Vertices
public import SquarePacking.CubePacking.SideThree.Patch.Triangle.Test

/-! # Real bounds supplied by a leaf of the triangle certificate -/

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.Patch.Triangle
noncomputable section

def H : ℝ := scale
theorem H_pos : 0 < H := by norm_num [H, scale]

namespace Vec

def real (u : Vec ℤ) : Vec ℝ := ⟨u.a, u.b, u.c⟩
def norm₁ (u : Vec ℝ) := |u.a| + |u.b| + |u.c|

@[simp] theorem real_sq (u : Vec ℤ) : (u.sq : ℝ) = u.real.sq := by
  simp [sq, dot, real]

@[simp] theorem real_total (u : Vec ℤ) : (u.total : ℝ) = u.real.total := by
  simp [total, real]

@[simp] theorem real_cross (u v : Vec ℤ) : (u.cross v).real = u.real.cross v.real := by
  simp [cross, real]

@[simp] theorem real_first (u : Vec ℤ) (x : ℤ) : (u.first x).real = u.real.first x := by
  simp [first, real]

@[simp] theorem real_second (u : Vec ℤ) (x : ℤ) : (u.second x).real = u.real.second x := by
  simp [second, real]

theorem unit_bounds {u : Vec ℝ} (hu : u.sq = 1) :
    |u.a| ≤ 1 ∧ |u.b| ≤ 1 ∧ |u.c| ≤ 1 ∧ 1 ≤ u.norm₁ ∧ u.norm₁ ≤ 2 := by
  have hs : |u.a|^2 + |u.b|^2 + |u.c|^2 = 1 := by
    simpa [sq, dot, pow_two, ← abs_mul, abs_mul_self] using hu
  have ha : |u.a| ≤ 1 := by nlinarith [sq_nonneg |u.b|, sq_nonneg |u.c|]
  have hb : |u.b| ≤ 1 := by nlinarith [sq_nonneg |u.a|, sq_nonneg |u.c|]
  have hc : |u.c| ≤ 1 := by nlinarith [sq_nonneg |u.a|, sq_nonneg |u.b|]
  refine ⟨ha, hb, hc, ?_, ?_⟩
  · unfold norm₁
    linarith only [hs, sq_le (abs_nonneg _) ha, sq_le (abs_nonneg _) hb, sq_le (abs_nonneg _) hc]
  · unfold norm₁
    nlinarith only [hs, sq_nonneg (|u.a| - 3 / 5), sq_nonneg (|u.b| - 3 / 5),
      sq_nonneg (|u.c| - 3 / 5)]

end Vec

namespace Interval

def Has (i : Interval) (x : ℝ) := (i.lo : ℝ) ≤ x ∧ x ≤ i.hi

variable {i j : Interval} {x y : ℝ}

theorem Has.split (h : i.Has x) : i.left.Has x ∨ i.right.Has x :=
  (le_total x (i.mid : ℝ)).imp (fun e => ⟨h.1, e⟩) (fun e => ⟨e, h.2⟩)

theorem Has.times (h : i.Has x) (k : ℤ) : (i.times k).Has (k * x) := by
  simp only [Has, Interval.times, Int.cast_min, Int.cast_max, Int.cast_mul]
  rcases le_total 0 (k : ℝ) with e | e
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left h.1 e),
      le_max_of_le_right (mul_le_mul_of_nonneg_left h.2 e)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left h.2 e),
      le_max_of_le_left (mul_le_mul_of_nonpos_left h.1 e)⟩

theorem Has.plus (h : i.Has x) (g : j.Has y) : (i.plus j).Has (x + y) := by
  simpa only [Has, Interval.plus, Int.cast_add] using
    And.intro (add_le_add h.1 g.1) (add_le_add h.2 g.2)

theorem Has.bounds (h : i.Has x) : 0 ≤ (i.small : ℝ) ∧ (i.small : ℝ) ≤ |x| ∧ |x| ≤ i.mag := by
  simp only [small, mag, Int.cast_max, Int.cast_zero, Int.cast_neg]
  refine ⟨le_max_left .., max_le (abs_nonneg _) (max_le (h.1.trans (le_abs_self _))
    ((neg_le_neg h.2).trans (neg_le_abs _))), ?_⟩
  rw [abs_le']
  exact ⟨le_max_of_le_left h.2, le_max_of_le_right (neg_le_neg h.1)⟩

theorem Has.scaled (h : i.Has (H * x)) :
    0 ≤ (i.small : ℝ) ∧ (i.small : ℝ) ≤ H * |x| ∧ H * |x| ≤ i.mag := by
  simpa only [abs_mul, abs_of_pos H_pos] using h.bounds

end Interval

namespace Box
def Holds (q : Box) (v : Vec ℝ) : Prop :=
  q.x.Has (H * v.a) ∧ q.y.Has (H * v.b) ∧ q.z.Has (H * v.c)

variable {q : Box} {v : Vec ℝ}

theorem Holds.split (h : q.Holds v) (i : Char) :
    (q.lower i).Holds v ∨ (q.upper i).Holds v := by
  rcases h with ⟨a, b, c⟩
  unfold lower upper
  split_ifs
  · exact a.split.imp (fun t => ⟨t, b, c⟩) (fun t => ⟨t, b, c⟩)
  · exact b.split.imp (fun t => ⟨a, t, c⟩) (fun t => ⟨a, t, c⟩)
  · exact c.split.imp (fun t => ⟨a, b, t⟩) (fun t => ⟨a, b, t⟩)

theorem Holds.dot (h : q.Holds v) (u : Vec ℤ) :
    (q.dot u).Has (H * u.real.dot v) := by
  have t := ((h.1.times u.a).plus (h.2.1.times u.b)).plus (h.2.2.times u.c)
  convert t using 1
  · rfl
  unfold Vec.dot Vec.real
  ring

private theorem coordinate {i : Interval} {x : ℝ} (h : i.Has (H * x)) (hx : |x| ≤ 1) :
    (i.small : ℝ)^2 ≤ H^2 * x^2 ∧ H^2 * x^2 ≤ (i.mag : ℝ)^2 ∧
      2 * H * i.small + H^2 * x^2 - (i.small : ℝ)^2 ≤ 2 * H^2 * |x| := by
  obtain ⟨hl, hm, hu⟩ := h.scaled
  have hn := hl.trans hm
  have ht := mul_nonneg (sub_nonneg.mpr hm)
    (show 0 ≤ 2 * H - (H * |x| + i.small) by
      linarith only [hm, mul_le_mul_of_nonneg_left hx H_pos.le])
  rw [← sq_abs x, ← mul_pow H]
  refine ⟨pow_le_pow_left₀ hl hm 2, pow_le_pow_left₀ hn hu 2, ?_⟩
  nlinarith only [ht]

theorem Holds.sphere (h : q.Holds v) (hv : v.sq = 1) :
    q.small.sq ≤ scale^2 ∧ scale^2 ≤ q.big.sq ∧ (q.floorSum : ℝ) ≤ 2 * H^2 * v.norm₁ := by
  obtain ⟨a, b, c, d, _⟩ := Vec.unit_bounds hv
  obtain ⟨a₁, a₂, a₃⟩ := coordinate h.1 a
  obtain ⟨b₁, b₂, b₃⟩ := coordinate h.2.1 b
  obtain ⟨c₁, c₂, c₃⟩ := coordinate h.2.2 c
  have e : H^2 * v.a^2 + H^2 * v.b^2 + H^2 * v.c^2 = H^2 := by
    unfold Vec.sq Vec.dot at hv
    linear_combination H^2 * hv
  have lo : (q.small.sq : ℝ) ≤ H^2 := by
    rw [Vec.real_sq]
    simp only [small, Vec.real, Vec.sq, Vec.dot]
    linarith only [a₁, b₁, c₁, e]
  have hi : H^2 ≤ (q.big.sq : ℝ) := by
    rw [Vec.real_sq]
    simp only [big, Vec.real, Vec.sq, Vec.dot]
    linarith only [a₂, b₂, c₂, e]
  refine ⟨by unfold H at lo; exact_mod_cast lo, by unfold H at hi; exact_mod_cast hi, ?_⟩
  simp only [floorSum, Int.cast_max, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, ← show H = (scale : ℝ) from rfl]
  apply max_le
  · linarith only [mul_le_mul_of_nonneg_left d (sq_nonneg H)]
  · rw [Vec.real_sq, Vec.real_total]
    simp only [small, Vec.real, Vec.sq, Vec.dot, Vec.total, Vec.norm₁]
    linarith only [a₃, b₃, c₃, e]

end Box
end

end SquarePacking.CubePacking.Seventeen.Patch.Triangle
