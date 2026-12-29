module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Clipping the tilt at a column interface

Keep the two overlap fractions separate when absorbing errors. This
makes the bound uniform as one overlap shrinks to zero.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Deficiency.Ordered

/-- Remove the same floor from both magnitudes, retaining the signs. -/
def clip (t x : ℝ) := max (x - t) 0 - max (-x - t) 0

/-- Gap price from (O2), twice the sawtooth supremum. At zero offset
the two phase samples coincide, so the second branch is absent. -/
def price (p A B : ℝ) :=
  if p = 0 then |A - B| else
    max ((1 - p) * |A - B| + p * (A + B)) (p * |A - B| - (1 - p) * (A + B))

variable {p q A B t x y : ℝ}

private theorem clip_of_le (ht : 0 ≤ t) (hx : t ≤ x) : clip t x = x - t := by
  rw [clip, max_eq_left (by linarith : 0 ≤ x - t), max_eq_right (by linarith : -x - t ≤ 0),
    sub_zero]

private theorem clip_zero (hx : x ≤ t) (hy : -x ≤ t) : clip t x = 0 := by
  rw [clip, max_eq_right (by linarith : x - t ≤ 0), max_eq_right (by linarith : -x - t ≤ 0),
    sub_self]

private theorem clip_neg (t x : ℝ) : clip t (-x) = -clip t x := by
  simp [clip]

private theorem clip_mono (t : ℝ) : Monotone (clip t) := by
  intro a b h
  exact sub_le_sub (max_le_max (sub_le_sub_right h _) le_rfl)
    (max_le_max (sub_le_sub_right (neg_le_neg h) _) le_rfl)

theorem clip_shift (ht : 0 ≤ t) (x : ℝ) : |clip t x - x| ≤ t := by
  rcases le_total t x with h | h
  · rw [clip_of_le ht h, abs_le]
    constructor <;> linarith
  rcases le_total t (-x) with g | g
  · have eq := clip_of_le ht g
    rw [clip_neg] at eq
    rw [abs_le]
    constructor <;> linarith
  rw [clip_zero h g, abs_le]
  constructor <;> linarith

theorem abs_clip_le (ht : 0 ≤ t) (x : ℝ) : |clip t x| ≤ |x| := by
  have h : clip t |x| ≤ |x| := by
    rw [clip, max_eq_right (by linarith [abs_nonneg x] : -|x| - t ≤ 0), sub_zero]
    exact max_le (by linarith) (abs_nonneg x)
  rw [abs_le]
  have a := (clip_mono t (neg_le_abs x)).trans h
  rw [clip_neg] at a
  exact ⟨by linarith, (clip_mono t (le_abs_self x)).trans h⟩

@[simp] theorem clip_origin (t : ℝ) : clip t 0 = 0 := by simp [clip]

private theorem clip_diff (ht : 0 ≤ t) (h : y ≤ x) : clip t x - clip t y ≤ x - y := by
  rcases le_total t x with hx | hx
  · rw [clip_of_le ht hx]
    linarith [(abs_le.mp (clip_shift ht y)).1]
  rcases le_total t (-y) with hy | hy
  · have eq := clip_of_le ht hy
    rw [clip_neg] at eq
    linarith [(abs_le.mp (clip_shift ht x)).2]
  rw [clip_zero hx (by linarith), clip_zero (by linarith : y ≤ t) hy]
  linarith

theorem snapped_price (ht : 0 ≤ t) (A B : ℝ) :
    price 0 (clip t A) (clip t B) ≤ |A - B| := by
  rw [price, ite_eq_left rfl]
  rcases le_total B A with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (clip_mono t h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact clip_diff ht h
  · rw [abs_sub_comm, abs_sub_comm A, abs_of_nonneg (sub_nonneg.mpr (clip_mono t h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact clip_diff ht h

-- For x = max A B and y = max (-A) (-B) the two branches are
-- x + (q-p)y and y + (p-q)x. This also holds after clipping.
private theorem branch_eq (h : p + q = 1) (A B : ℝ) :
    q * |A - B| + p * (A + B) = max A B + (q - p) * max (-A) (-B) ∧
    p * |A - B| - q * (A + B) = max (-A) (-B) + (p - q) * max A B := by
  rcases le_total B A with ha | ha
  · rw [max_eq_left ha, max_eq_right (neg_le_neg ha), abs_of_nonneg (sub_nonneg.mpr ha)]
    constructor <;> linarith only [congrArg (· * A) h, congrArg (· * B) h]
  · rw [max_eq_right ha, max_eq_left (neg_le_neg ha), abs_of_nonpos (sub_nonpos.mpr ha)]
    constructor <;> linarith only [congrArg (· * A) h, congrArg (· * B) h]

private theorem active (ht : 0 ≤ t) (hx : t ≤ x) (hr : |y| ≤ 1) (b : ℝ) :
    clip t x + y * clip t b ≤ x + y * b := by
  have err := (le_abs_self _).trans ((abs_mul y (clip t b - b)).le.trans
    (mul_le_mul hr (clip_shift ht b) (abs_nonneg _) zero_le_one))
  rw [clip_of_le ht hx]
  linarith

private theorem clip_branch {Z : ℝ} (ht : 0 ≤ t) (hxy : 0 ≤ x + y)
    (r : ℝ) (hr : |r| ≤ 1) (hz : 0 ≤ Z)
    (hx : x + r * y ≤ Z) (hy : y + -r * x ≤ Z) :
    clip t x + r * clip t y ≤ Z := by
  rcases le_total t x with lx | lx
  · exact (active ht lx hr y).trans hx
  rcases le_total t y with ly | ly
  · have nx := (clip_mono t lx).trans_eq (clip_zero le_rfl (by linarith : -t ≤ t))
    have ny : 0 ≤ clip t y := by rw [clip_of_le ht ly]; linarith
    have other := (active ht ly (show |-r| ≤ 1 by rwa [abs_neg]) x).trans hy
    linarith only [other, mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 1 + r by linarith [(abs_le.mp hr).1]) nx,
      mul_nonneg (show 0 ≤ 1 - r by linarith [(abs_le.mp hr).2]) ny]
  rw [clip_zero lx (by linarith), clip_zero ly (by linarith), mul_zero, add_zero]
  exact hz

private theorem dominant (hp : 0 ≤ p) (h : p + q = 1)
    (hxy : 0 ≤ x + y) (win : y + (p - q) * x ≤ x + (q - p) * y) :
    p * max x y ≤ x + (q - p) * y := by
  have d : 0 ≤ q * x - p * y := by
    linarith only [win, congrArg (· * x) h, congrArg (· * y) h]
  rcases le_total y x with h₁ | h₁
  · rw [max_eq_left h₁]
    have e : x + (q - p) * y - p * x = q ^ 2 * (x + y) + p * (q * x - p * y) := by
      rw [show q = 1 - p by linarith]; ring
    rw [← sub_nonneg, e]
    exact add_nonneg (mul_nonneg (sq_nonneg _) hxy) (mul_nonneg hp d)
  · rw [max_eq_right h₁]
    have h₀ : 0 ≤ 1 - 3 * p * q := by
      linarith only [sq_nonneg (p - q), congrArg (· ^ 2) h]
    have e : x + (q - p) * y - p * y = (1 - 3 * p * q) * (x + y) + 3 * p * (q * x - p * y) := by
      rw [show q = 1 - p by linarith]; ring
    rw [← sub_nonneg, e]
    exact add_nonneg (mul_nonneg h₀ hxy) (mul_nonneg (by linarith) d)

variable {u κ T : ℝ}

private theorem absorb (hp : 0 ≤ p) (h : p + q = 1) (hxy : 0 ≤ x + y)
    (win : y + (p - q) * x ≤ x + (q - p) * y) (hu : u ≤ κ * t)
    (nk : 0 ≤ κ) (ht : t ≤ max x y) (err : x + (q - p) * y ≤ T + p * u) :
    (1 - κ) * (x + (q - p) * y) ≤ T := by
  have pay := (mul_le_mul_of_nonneg_left ht hp).trans (dominant hp h hxy win)
  linarith only [err, mul_le_mul_of_nonneg_left hu hp, mul_le_mul_of_nonneg_left pay nk]

/-- The overlaps may be arbitrarily short. No inverse overlap length
enters the coefficient of the loss. -/
theorem price_estimate (hp : 0 < p) (hq : 0 ≤ q) (h : p + q = 1) (ht : 0 ≤ t)
    (nk : 0 ≤ κ) (sk : κ ≤ 1) (hu : u ≤ κ * t) (nt : 0 ≤ T)
    (first : q * |A - B| + p * (A + B) ≤ T + p * u)
    (second : p * |A - B| - q * (A + B) ≤ T + q * u) :
    (1 - κ) * price p (clip t A) (clip t B) ≤ T := by
  let x := max A B
  let y := max (-A) (-B)
  have hxy : 0 ≤ x + y := by
    dsimp [x, y]
    linarith only [le_max_left A B, le_max_left (-A) (-B)]
  have hr : |q - p| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨e₁, e₂⟩ := branch_eq h A B
  rw [e₁] at first
  rw [e₂] at second
  have eq : price p (clip t A) (clip t B) =
      max (clip t x + (q - p) * clip t y) (clip t y + (p - q) * clip t x) := by
    obtain ⟨b₁, b₂⟩ := branch_eq h (clip t A) (clip t B)
    rw [price, ite_eq_right hp.ne', show 1 - p = q by linarith, b₁, b₂, ← clip_neg, ← clip_neg,
      ← (clip_mono t).map_max, ← (clip_mono t).map_max]
  rw [eq]
  rcases le_total (max x y) t with sm | big
  · obtain ⟨sx, sy⟩ := max_le_iff.mp sm
    rw [clip_zero sx (by linarith), clip_zero sy (by linarith)]
    simpa using nt
  let U := x + (q - p) * y
  let V := y + (p - q) * x
  have nz : 0 ≤ max U V := by
    have hm := ht.trans big
    rcases le_total V U with win | win
    · exact ((mul_nonneg hp.le hm).trans (dominant hp.le h hxy win)).trans (le_max_left ..)
    · rw [max_comm x y] at hm
      exact ((mul_nonneg hq hm).trans (dominant hq ((add_comm q p).trans h)
        (by rwa [add_comm] : 0 ≤ y + x) win)).trans (le_max_right ..)
  apply le_trans (b := (1 - κ) * max U V)
  · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr sk)
    apply max_le
    · exact clip_branch ht hxy _ hr nz (le_max_left ..)
        (by rw [neg_sub]; exact le_max_right ..)
    · exact clip_branch ht (by rwa [add_comm]) _ (by rwa [abs_sub_comm]) nz (le_max_right ..)
        (by rw [neg_sub]; exact le_max_left ..)
  rcases le_total V U with win | win
  · rw [max_eq_left win]
    exact absorb hp.le h hxy win hu nk big first
  · rw [max_eq_right win]
    exact absorb hq ((add_comm q p).trans h) (by rwa [add_comm]) win hu nk
      (by rwa [max_comm]) second

/-- The price always pays the change in magnitude, even across a sign change. -/
theorem magnitude_le_price (hp : 0 ≤ p) (sp : p < 1) (A B : ℝ) :
    abs (|A| - |B|) ≤ price p A B := by
  have diff := abs_abs_sub_abs_le_abs_sub A B
  have add : abs (|A| - |B|) ≤ |A + B| := by
    simpa only [abs_neg, sub_neg_eq_add] using abs_abs_sub_abs_le_abs_sub A (-B)
  unfold price
  split
  · exact diff
  rcases le_total 0 (A + B) with h | h
  · rw [abs_of_nonneg h] at add
    exact le_max_of_le_left (by
      linarith only [mul_le_mul_of_nonneg_left diff (sub_nonneg.mpr sp.le),
        mul_le_mul_of_nonneg_left add hp])
  · rw [abs_of_nonpos h] at add
    exact le_max_of_le_right (by
      linarith only [mul_le_mul_of_nonneg_left diff hp,
        mul_le_mul_of_nonneg_left add (sub_nonneg.mpr sp.le)])

theorem clip_price (hp : 0 ≤ p) (sp : p < 1) (ht : 0 ≤ t) (A B : ℝ) :
    price p (clip t A) (clip t B) ≤ price p A B := by
  rcases hp.eq_or_lt with h | h
  · subst p
    simpa [price] using snapped_price ht A B
  have nonneg := (abs_nonneg _).trans (magnitude_le_price hp sp A B)
  simpa only [sub_zero, one_mul] using
    (price_estimate (A := A) (B := B) (κ := 0) (u := 0) h (sub_nonneg.mpr sp.le)
      (by ring) ht le_rfl zero_le_one (by simp) nonneg
      (by simp only [price, ite_eq_right h.ne', mul_zero, add_zero]; exact le_max_left ..)
      (by simp only [price, ite_eq_right h.ne', mul_zero, add_zero]; exact le_max_right ..))

/-- Directly from the four midpoint constraints in (O14), with R a
common additive error and u the cost of a unit shift in the weights. -/
theorem overlap_price {m₁ m₂ F R : ℝ}
    (hp : 0 < p) (hq : 0 < q) (h : p + q = 1) (ht : 0 ≤ t)
    (nk : 0 ≤ κ) (sk : κ ≤ 1) (hu : 2 * u ≤ κ * t) (nf : 0 ≤ F) (nr : 0 ≤ R)
    (area : q * m₁ + p * m₂ ≤ F + R)
    (lower : q * |A - B| ≤ 2 * m₁ + p * u + R)
    (upper : p * |A - B| ≤ 2 * m₂ + q * u + R)
    (shift : |2 * (m₂ - m₁) - (A + B)| ≤ u + R) :
    (1 - κ) * price p (clip t A) (clip t B) ≤ 2 * F + 4 * R := by
  apply price_estimate hp hq.le h ht nk sk hu (by linarith)
  · linarith only [area, lower, congrArg (· * m₁) h,
      mul_le_mul_of_nonneg_left (abs_le.mp shift).1 hp.le,
      mul_le_mul_of_nonneg_right (show p ≤ 1 by linarith) nr]
  · linarith only [area, upper, congrArg (· * m₂) h,
      mul_le_mul_of_nonneg_left (abs_le.mp shift).2 hq.le,
      mul_le_mul_of_nonneg_right (show q ≤ 1 by linarith) nr]

end SquarePacking.Deficiency.Ordered
