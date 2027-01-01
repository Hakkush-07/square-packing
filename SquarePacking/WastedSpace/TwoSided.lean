module

public import SquarePacking.Deficiency.StrictRectangle
public import SquarePacking.WastedSpace.BelowInteger
import SquarePacking.Finite.TileBounds
import SquarePacking.WastedSpace.BoundaryCost
import Mathlib.Algebra.Order.Round

/-! # Waste when both sides of a rectangle must decrease

For a strict width constraint the relevant fraction is measured from the
largest integer strictly below the target. Up to half a unit the ordinary
boundary defect detects it. In the other half, enlarge the packing into
the half-unit interval below the ceiling and count chords there.
-/

@[expose] public section
noncomputable section

open Filter

namespace SquarePacking.WastedSpace

/-- The fractional part from the left at a positive side length, equal to
one at positive integers. -/
def leftFract (a : ℝ) : ℝ := a + 1 - ⌈a⌉₊

@[simp] theorem leftFract_natCast (k : ℕ) : leftFract k = 1 := by
  simp [leftFract]

theorem leftFract_pos {a : ℝ} (ha : 0 < a) : 0 < leftFract a :=
  sub_pos.mpr (Nat.ceil_lt_add_one ha.le)

theorem leftFract_le_one (a : ℝ) : leftFract a ≤ 1 := by
  unfold leftFract
  linarith [Nat.le_ceil a]

private theorem near_left {a : ℝ} (ha : 0 < a) (h : a < (⌈a⌉₊ : ℝ) - 1 / 2) :
    integerDistance a = leftFract a := by
  have eq : round a = (⌈a⌉₊ : ℤ) - 1 := by
    apply round_eq_iff.mpr
    rw [Set.mem_Ico, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    constructor <;> linarith [Nat.ceil_lt_add_one ha.le]
  rw [integerDistance, eq, Int.cast_sub, Int.cast_natCast, Int.cast_one,
    show a - (↑⌈a⌉₊ - 1) = leftFract a by unfold leftFract; ring,
    abs_of_pos (leftFract_pos ha)]

private theorem compare_powers {t p : ℝ} (ht : 0 ≤ t) (hp : t ≤ p) :
    min t (t ^ (3 / 8 : ℝ)) ≤ min p (p ^ (3 / 5 : ℝ)) := by
  refine le_min ((min_le_left ..).trans hp) ?_
  rcases le_total p 1 with small | large
  · exact ((min_le_left ..).trans hp).trans
      (Real.self_le_rpow_of_le_one (ht.trans hp) small (by norm_num))
  · exact (min_le_right ..).trans ((Real.rpow_le_rpow ht hp (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le large (by norm_num)))

private theorem waste_le_gap {x y w b a : ℝ} {n : ℕ} (P : Packing (Fin n) x y)
    (hw : 0 < w) (hb : 0 < b) (hx : x ≤ w) (hy : y ≤ b) (h : w ≤ a) :
    minimumRectWaste w b ≤ a * b - n := by
  have count := (nonempty_packing_iff hw.le hb.le).mp ⟨P.enlarge hx hy⟩
  exact sub_le_sub (mul_le_mul_of_nonneg_right h hb.le) (Nat.cast_le.mpr count)

/-- Reducing just the width below `a` costs at least a constant times
`min(t,t^(3/8))` for `t = b Δ(a)`, even if the height stays equal to `b`. -/
theorem strict_width_waste :
    ∃ c > (0 : ℝ), ∀ {a b x y : ℝ} {n : ℕ}, 0 < a → 0 < b → x < a → y ≤ b →
      Packing (Fin n) x y →
      let t := b * leftFract a
      c * min t (t ^ (3 / 8 : ℝ)) ≤ a * b - n := by
  obtain ⟨A, _, rigid⟩ := exists_realRectangleRigidity
  obtain ⟨d, hd, rect, _⟩ := uniformWaste_of_rigidity rigid
  obtain ⟨e, he, below⟩ := minimumRectWaste_below_integer_real
  let c := min 1 (min d e)
  have hc : 0 < c := lt_min one_pos (lt_min hd he)
  refine ⟨c, hc, ?_⟩
  intro a b x y n ha hb hx hy P t
  have ht : 0 < t := mul_pos hb (leftFract_pos ha)
  rcases lt_or_ge a ((⌈a⌉₊ : ℝ) - 1 / 2) with left | right
  · have hp : t ≤ rectangleBoundaryDefect a b := by
      rw [rectangleBoundaryDefect, near_left ha left]
      exact le_max_right ..
    exact (mul_le_mul ((min_le_right ..).trans (min_le_left ..))
      (compare_powers ht.le hp) (by positivity) hd.le).trans
      ((rect a b ha hb).trans (waste_le_gap P ha hb hx.le hy le_rfl))
  have k : (1 : ℝ) ≤ ⌈a⌉₊ := by exact_mod_cast Nat.one_le_ceil_iff.mpr ha
  by_cases tall : 1 ≤ b
  · let w := max x ((⌈a⌉₊ : ℝ) - 1 / 2)
    have hw : 0 < w := lt_of_lt_of_le (by linarith) (le_max_right ..)
    have le : t ≤ b := mul_le_of_le_one_right hb.le (leftFract_le_one a)
    have h := below hw tall (le_max_right ..)
      (max_lt (hx.trans_le (Nat.le_ceil a)) (by linarith))
    exact (mul_le_mul ((min_le_right ..).trans (min_le_right ..))
      ((min_le_right ..).trans (Real.rpow_le_rpow ht.le le (by norm_num)))
      (by positivity) he.le).trans
      (h.trans (waste_le_gap P hw hb (le_max_left ..) hy (max_le hx.le right)))
  · have empty : n = 0 := by
      by_contra! hn
      obtain ⟨lo, hi⟩ := (Finite.center_range (P.contained ⟨0, Nat.pos_of_ne_zero hn⟩)).2
      linarith
    have small : leftFract a ≤ a := by unfold leftFract; linarith
    rw [empty, Nat.cast_zero, sub_zero, mul_comm a]
    exact (mul_le_of_le_one_left (by positivity) (min_le_left .. : c ≤ 1)).trans
      ((min_le_left ..).trans (mul_le_mul_of_nonneg_left small hb.le))

/-- The two-sided rectangle waste estimate holds at every positive pair
of real side lengths, with one absolute constant for all aspect ratios. -/
theorem two_sided_rectangle_waste :
    ∃ c > (0 : ℝ), ∀ {a b : ℝ}, 0 < a → 0 < b →
      let T := max (b * leftFract a) (a * leftFract b)
      c * min T (T ^ (3 / 8 : ℝ)) ≤ a * b - strictRectPackingNumber a b := by
  obtain ⟨c, hc, bound⟩ := strict_width_waste
  refine ⟨c, hc, ?_⟩
  intro a b ha hb T
  obtain ⟨x, y, _, hx, _, hy, ⟨P⟩⟩ := strictRectPackingNumber_attained ha hb
  unfold T
  rcases le_total (a * leftFract b) (b * leftFract a) with h | h
  · rw [max_eq_left h]
    exact bound ha hb hx hy.le P
  · rw [max_eq_right h, mul_comm a b]
    exact bound hb ha hy hx.le P.swapAxes

/-- At integer endpoints the longer side determines the lower bound. -/
theorem strict_rectangle_integer_waste :
    ∃ c > (0 : ℝ), ∀ {a b : ℕ}, 0 < a → 0 < b →
      c * (max (a : ℝ) b) ^ (3 / 8 : ℝ) ≤ (a : ℝ) * b - strictRectPackingNumber a b := by
  obtain ⟨c, hc, lower⟩ := two_sided_rectangle_waste
  refine ⟨c, hc, ?_⟩
  intro a b ha hb
  have h := lower (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)
  have one : 1 ≤ max (a : ℝ) b :=
    (show (1 : ℝ) ≤ a by exact_mod_cast ha).trans (le_max_left ..)
  simpa only [leftFract_natCast, mul_one, max_comm (b : ℝ) (a : ℝ),
    min_eq_right (Real.rpow_le_self_of_one_le one (by norm_num : (3 / 8 : ℝ) ≤ 1))] using h

/-- At small boundary defect the strictly fitting grid is optimal and
the exact loss is the area of its two border strips, counted once. -/
theorem strict_rectangle_small_defect {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (small : max (b * leftFract a) (a * leftFract b) ≤ 1 / 2) :
    a * b - strictRectPackingNumber a b =
      b * leftFract a + a * leftFract b - leftFract a * leftFract b := by
  have grid {u : ℝ} (hu : 0 < u) :
      ((⌈u⌉₊ - 1 : ℕ) : ℝ) = u - leftFract u := by
    rw [Nat.cast_sub (Nat.one_le_ceil_iff.mpr hu), Nat.cast_one, leftFract]
    ring
  have pos := leftFract_pos ha
  have pos' := leftFract_pos hb
  have xa : ((⌈a⌉₊ - 1 : ℕ) : ℝ) < a := by rw [grid ha]; exact sub_lt_self _ pos
  have yb : ((⌈b⌉₊ - 1 : ℕ) : ℝ) < b := by rw [grid hb]; exact sub_lt_self _ pos'
  have room : a * b ≤ ((⌈a⌉₊ - 1 : ℕ) : ℝ) * ((⌈b⌉₊ - 1 : ℕ) : ℝ) + 1 := by
    rw [grid ha, grid hb]
    obtain ⟨x, y⟩ := max_le_iff.mp small
    linarith only [x, y, mul_pos pos pos']
  rw [strictRectPackingNumber_eq_grid xa yb room, Nat.cast_mul, grid ha, grid hb]
  ring

/-- The loss eventually exceeds any fixed positive multiple of the sum,
uniformly even when the two left fractions tend to zero. -/
theorem strict_rectangle_arbitrary_multiple {K : ℝ} (hK : 0 < K) :
    ∃ B : ℝ, ∀ {a b : ℝ}, B ≤ a → B ≤ b →
      (strictRectPackingNumber a b : ℝ) < a * b - K * (leftFract a + leftFract b) := by
  obtain ⟨c, hc, bound⟩ := two_sided_rectangle_waste
  have grow : Tendsto (fun m : ℝ => c * m ^ (3 / 8 : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).mpr (tendsto_rpow_atTop (by norm_num))
  obtain ⟨B, big⟩ := eventually_atTop.mp (grow.eventually_gt_atTop (2 * K))
  refine ⟨max 1 B, ?_⟩
  intro a b ha hb
  let m := min a b
  let s := max (leftFract a) (leftFract b)
  let T := max (b * leftFract a) (a * leftFract b)
  have hm : 1 ≤ m := (le_max_left ..).trans (le_min ha hb)
  have pm := zero_lt_one.trans_le hm
  have pa := pm.trans_le (min_le_left ..)
  have pb := pm.trans_le (min_le_right ..)
  have ps : 0 < s := (leftFract_pos pa).trans_le (le_max_left ..)
  have hs : s ≤ 1 := max_le (leftFract_le_one a) (leftFract_le_one b)
  have prod : m * s ≤ T := by
    unfold s
    rw [mul_max_of_nonneg _ _ pm.le]
    exact max_le_max
      (mul_le_mul_of_nonneg_right (min_le_right ..) (leftFract_pos pa).le)
      (mul_le_mul_of_nonneg_right (min_le_left ..) (leftFract_pos pb).le)
  have scale : m ^ (3 / 8 : ℝ) * s ≤ min T (T ^ (3 / 8 : ℝ)) := by
    refine le_min ((mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le hm (by norm_num)) ps.le).trans prod) ?_
    apply le_trans _ (Real.rpow_le_rpow (mul_pos pm ps).le prod (by norm_num))
    rw [Real.mul_rpow pm.le ps.le]
    exact mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one ps.le hs (by norm_num))
      (by positivity)
  have large : 2 * K < c * m ^ (3 / 8 : ℝ) :=
    big m ((le_max_right ..).trans (le_min ha hb))
  have loss : K * (leftFract a + leftFract b) < a * b - strictRectPackingNumber a b := calc
    _ ≤ 2 * K * s := by
      rw [mul_right_comm 2 K s, two_mul, mul_comm _ K]
      exact mul_le_mul_of_nonneg_left (add_le_add (le_max_left ..) (le_max_right ..)) hK.le
    _ < c * m ^ (3 / 8 : ℝ) * s := mul_lt_mul_of_pos_right large ps
    _ ≤ a * b - strictRectPackingNumber a b := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left scale hc.le).trans (bound pa pb)
  linarith only [loss]

/-- The two-sided sum bound for sufficiently large real sides (SquareMath Q-009). -/
theorem strict_rectangle_sum :
    ∃ B : ℝ, ∀ {a b : ℝ}, B ≤ a → B ≤ b →
      (strictRectPackingNumber a b : ℝ) < a * b - leftFract a - leftFract b := by
  simpa only [one_mul, sub_add_eq_sub_sub] using strict_rectangle_arbitrary_multiple one_pos

end SquarePacking.WastedSpace
