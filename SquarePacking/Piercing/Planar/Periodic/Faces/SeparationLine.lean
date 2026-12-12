module

public import SquarePacking.Piercing.Planar.Periodic.Faces.CircularOrder
import Mathlib.Tactic.LinearCombination

/-! # Separating sites of distinct empty circles

The difference of squared distances to the two centres is affine.
Its level at the difference of squared radii separates the two sets
of sites. Any site reaching that level belongs to both circles.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking

def powerDiff (c d p : Point 2) : ℝ := distanceSq p d - distanceSq p c

theorem powerDiff_sub (c d p q : Point 2) :
    powerDiff c d p - powerDiff c d q =
      2 * ((c 0 - d 0) * (p 0 - q 0) + (c 1 - d 1) * (p 1 - q 1)) := by
  unfold powerDiff distanceSq
  ring

theorem powerDiff_segment (c d x y : Point 2) (t : ℝ) :
    powerDiff c d ((1 - t) • x + t • y) =
      (1 - t) * powerDiff c d x + t * powerDiff c d y := by
  simp only [powerDiff, distanceSq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem powerDiff_triangle (c d x y z : Point 2) {a b r : ℝ} (hsum : a + b + r = 1) :
    powerDiff c d (a • x + b • y + r • z) =
      a * powerDiff c d x + b * powerDiff c d y + r * powerDiff c d z := by
  rw [show r = 1 - a - b by linarith]
  simp only [powerDiff, distanceSq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

variable {P : PeriodicCover 2} {c d x y z u p q : Point 2} {t s a b r : ℝ}

theorem OnEmpty.powerDiff_ge (cx : OnEmpty P c x) (dp : OnEmpty P d p)
    (cz : OnEmpty P c z) : distanceSq p d - distanceSq x c ≤ powerDiff c d z := by
  rw [powerDiff, cx.eq cz]
  exact sub_le_sub_right (dp.2 _ cz.1) _

theorem OnEmpty.powerDiff_le (cx : OnEmpty P c x) (dp : OnEmpty P d p)
    (dq : OnEmpty P d q) : powerDiff c d q ≤ distanceSq p d - distanceSq x c := by
  rw [powerDiff, dp.eq dq]
  exact sub_le_sub_left (cx.2 _ dq.1) _

theorem OnEmpty.powerDiff_eq_right (cx : OnEmpty P c x) (dp : OnEmpty P d p)
    (cz : OnEmpty P c z) :
    powerDiff c d z = distanceSq p d - distanceSq x c ↔ OnEmpty P d z := by
  rw [powerDiff, cx.eq cz, sub_left_inj]
  exact ⟨fun h => ⟨cz.1, fun w hw => h.trans_le (dp.2 w hw)⟩, fun dz => dz.eq dp⟩

theorem OnEmpty.powerDiff_eq_left (cx : OnEmpty P c x) (dp : OnEmpty P d p)
    (dq : OnEmpty P d q) :
    powerDiff c d q = distanceSq p d - distanceSq x c ↔ OnEmpty P c q := by
  rw [powerDiff, dp.eq dq, sub_right_inj]
  exact ⟨fun h => ⟨dq.1, fun w hw => h.trans_le (cx.2 w hw)⟩, fun cq => cq.eq cx⟩

theorem OnEmpty.common_center (cx : OnEmpty P c x) (cy : OnEmpty P c y)
    (cz : OnEmpty P c z) (dx : OnEmpty P d x) (dy : OnEmpty P d y)
    (dz : OnEmpty P d z) (h : turn x y z ≠ 0) : c = d := by
  rcases h.lt_or_gt with h | h
  · have ht : 0 < turn y x z := by rw [turn_swap]; exact neg_pos.mpr h
    exact left_center_unique cy cx cz ht dy dx dz ht
  · exact left_center_unique cx cy cz h dx dy dz h

/-- Two distinct empty circles have at most two common sites. -/
theorem OnEmpty.common_pair (cx : OnEmpty P c x) (cy : OnEmpty P c y)
    (dx : OnEmpty P d x) (dy : OnEmpty P d y) (hxy : x ≠ y) (hcd : c ≠ d)
    (cz : OnEmpty P c z) (dz : OnEmpty P d z) : z = x ∨ z = y := by
  by_contra! h
  exact hcd (cx.common_center cy cz dx dy dz
    (cx.turn_ne_zero cy cz hxy h.1.symm h.2.symm))

theorem OnEmpty.powerDiff_segment_le (cx : OnEmpty P c x) (dp : OnEmpty P d p)
    (dq : OnEmpty P d q) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    powerDiff c d ((1 - s) • p + s • q) ≤ distanceSq p d - distanceSq x c := by
  rw [powerDiff_segment]
  linarith only [mul_le_mul_of_nonneg_left (cx.powerDiff_le dp dp) (sub_nonneg.mpr hs'),
    mul_le_mul_of_nonneg_left (cx.powerDiff_le dp dq) hs]

private theorem contact (cx : OnEmpty P c x) (cy : OnEmpty P c y)
    (dp : OnEmpty P d p) (dq : OnEmpty P d q)
    (ht : 0 < t) (ht' : t < 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (he : (1 - t) • x + t • y = (1 - s) • p + s • q) :
    OnEmpty P d x ∧ OnEmpty P d y := by
  have le := cx.powerDiff_segment_le dp dq hs hs'
  rw [← he, powerDiff_segment] at le
  have xge := cx.powerDiff_ge dp cx
  have yge := cx.powerDiff_ge dp cy
  have pos := sub_pos.mpr ht'
  rw [← cx.powerDiff_eq_right dp cx, ← cx.powerDiff_eq_right dp cy]
  constructor
  · refine le_antisymm ?_ xge
    apply le_of_mul_le_mul_left _ pos
    linarith only [le, mul_le_mul_of_nonneg_left yge ht.le]
  · refine le_antisymm ?_ yge
    apply le_of_mul_le_mul_left _ ht
    linarith only [le, mul_le_mul_of_nonneg_left xge pos.le]

/-- A point in the relative interiors of two chords of different
empty circles forces the same two endpoints, in either order. -/
theorem no_crossing (cx : OnEmpty P c x) (cy : OnEmpty P c y)
    (dp : OnEmpty P d p) (dq : OnEmpty P d q) (hxy : x ≠ y) (hpq : p ≠ q)
    (hcd : c ≠ d) (ht : 0 < t) (ht' : t < 1) (hs : 0 < s) (hs' : s < 1)
    (he : (1 - t) • x + t • y = (1 - s) • p + s • q) :
    x = p ∧ y = q ∨ x = q ∧ y = p := by
  obtain ⟨dx, dy⟩ := contact cx cy dp dq ht ht' hs.le hs'.le he
  obtain ⟨cp, cq⟩ := contact dp dq cx cy hs hs' ht.le ht'.le he.symm
  rcases cp.common_pair cq dp dq hpq hcd cx dx with hx | hx <;>
    rcases cp.common_pair cq dp dq hpq hcd cy dy with hy | hy
  · exact (hxy (hx.trans hy.symm)).elim
  · exact .inl ⟨hx, hy⟩
  · exact .inr ⟨hx, hy⟩
  · exact (hxy (hx.trans hy.symm)).elim

/-- A strict convex combination of three noncollinear sites lies strictly
on their side of the line separating the two groups of sites. -/
theorem OnEmpty.powerDiff_triangle_gt (cx : OnEmpty P c x) (cy : OnEmpty P c y)
    (cz : OnEmpty P c z) (dp : OnEmpty P d p) (hturn : turn x y z ≠ 0) (hcd : c ≠ d)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hsum : a + b + r = 1) :
    distanceSq p d - distanceSq x c < powerDiff c d (a • x + b • y + r • z) := by
  let L := distanceSq p d - distanceSq x c
  have pos {z : Point 2} (cz : OnEmpty P c z) {a : ℝ} (ha : 0 < a) :
      0 ≤ a * (powerDiff c d z - L) :=
    mul_nonneg ha.le (sub_nonneg.mpr (cx.powerDiff_ge dp cz))
  have hit {z : Point 2} (cz : OnEmpty P c z) {a : ℝ} (ha : 0 < a)
      (h : a * (powerDiff c d z - L) = 0) : OnEmpty P d z :=
    (cx.powerDiff_eq_right dp cz).mp (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha.ne'))
  rw [powerDiff_triangle c d x y z hsum]
  by_contra! h
  have sum : a * (powerDiff c d x - L) + b * (powerDiff c d y - L) +
      r * (powerDiff c d z - L) = 0 := by
    refine le_antisymm ?_ (add_nonneg (add_nonneg (pos cx ha) (pos cy hb)) (pos cz hr))
    change _ ≤ L at h
    linarith only [h, congrArg (fun v => v * L) hsum]
  obtain ⟨hxy, hz⟩ := (add_eq_zero_iff_of_nonneg
    (add_nonneg (pos cx ha) (pos cy hb)) (pos cz hr)).mp sum
  obtain ⟨hx, hy⟩ := (add_eq_zero_iff_of_nonneg (pos cx ha) (pos cy hb)).mp hxy
  exact hcd (cx.common_center cy cz (hit cx ha hx) (hit cy hb hy) (hit cz hr hz) hturn)

theorem triangle_ne_segment (cx : OnEmpty P c x) (cy : OnEmpty P c y) (cz : OnEmpty P c z)
    (dp : OnEmpty P d p) (dq : OnEmpty P d q) (hturn : turn x y z ≠ 0) (hcd : c ≠ d)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hsum : a + b + r = 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    a • x + b • y + r • z ≠ (1 - s) • p + s • q := by
  intro he
  have lt := cx.powerDiff_triangle_gt cy cz dp hturn hcd ha hb hr hsum
  rw [he] at lt
  exact lt.not_ge (cx.powerDiff_segment_le dp dq hs hs')

private theorem wedge_identity (c d x y z u : Point 2) :
    (powerDiff c d u - powerDiff c d x) * turn x y z =
      (powerDiff c d y - powerDiff c d x) * turn x u z +
        (powerDiff c d z - powerDiff c d x) * turn x y u := by
  rw [powerDiff_sub, powerDiff_sub, powerDiff_sub]
  unfold turn
  ring

/-- At a shared site an edge of another empty circle cannot point
strictly into the wedge between two chords. -/
theorem no_wedge (cx : OnEmpty P c x) (cy : OnEmpty P c y) (cz : OnEmpty P c z)
    (dx : OnEmpty P d x) (du : OnEmpty P d u) (hc : c ≠ d)
    (h : 0 < turn x y z) (h₁ : 0 < turn x y u) (h₂ : 0 < turn x u z) : False := by
  have le : (powerDiff c d u - powerDiff c d x) * turn x y z ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (cx.powerDiff_le dx du)) h.le
  rw [wedge_identity] at le
  have yg := mul_nonneg (sub_nonneg.mpr (cx.powerDiff_ge dx cy)) h₂.le
  have zg := mul_nonneg (sub_nonneg.mpr (cx.powerDiff_ge dx cz)) h₁.le
  obtain ⟨hy, hz⟩ := (add_eq_zero_iff_of_nonneg yg zg).mp
    (le_antisymm le (add_nonneg yg zg))
  have dy := (cx.powerDiff_eq_right dx cy).mp
    (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right h₂.ne'))
  have dz := (cx.powerDiff_eq_right dx cz).mp
    (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right h₁.ne'))
  exact hc (left_center_unique cx cy cz h dx dy dz h)

/-- Collinear chords of empty circles from the same site have
opposite directions unless their endpoints coincide. -/
theorem opposite_rays (cx : OnEmpty P c x) (cy : OnEmpty P c y)
    (dx : OnEmpty P d x) (du : OnEmpty P d u)
    (xy : x ≠ y) (xu : x ≠ u) (yu : y ≠ u) (h : turn x y u = 0) :
    (y 0 - x 0) * (u 0 - x 0) + (y 1 - x 1) * (u 1 - x 1) < 0 := by
  let dot := (y 0 - x 0) * (u 0 - x 0) + (y 1 - x 1) * (u 1 - x 1)
  change dot < 0
  by_contra! ge
  have eq : (powerDiff c d u - powerDiff c d x) * distanceSq x y =
      (powerDiff c d y - powerDiff c d x) * dot := by
    rw [powerDiff_sub, powerDiff_sub]
    unfold distanceSq dot
    unfold turn at h
    linear_combination 2 * ((y 0 - x 0) * (c 1 - d 1) - (y 1 - x 1) * (c 0 - d 0)) * h
  have lower : 0 ≤ (powerDiff c d u - powerDiff c d x) * distanceSq x y := by
    rw [eq]
    exact mul_nonneg (sub_nonneg.mpr (cx.powerDiff_ge dx cy)) ge
  have cu := (cx.powerDiff_eq_left dx du).mp (le_antisymm (cx.powerDiff_le dx du)
    (sub_nonneg.mp (nonneg_of_mul_nonneg_left lower (distanceSq_pos xy))))
  exact cx.turn_ne_zero cy cu xy xu yu h

end SquarePacking.Piercing.Planar
