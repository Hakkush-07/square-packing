module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Face
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A trimmed interval gives a genuine uncovered region

The transverse trim is measured from the upright projections
of the two centers. The upper and lower graphs are the exact
faces of the actual rotated squares.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

structure Trimmed (a b : UnitSquare) (η x : ℝ) : Prop where
  pos : 0 < η
  small : η ≤ 1 / 10
  lower : |a.angle| ≤ η / 64
  upper : |b.angle| ≤ η / 64
  pitch : |b.center.2 - a.center.2 - 1| ≤ η / 16
  xa : |x - a.center.1| ≤ 1 / 2 - η
  xb : |x - b.center.1| ≤ 1 / 2 - η

namespace Trimmed

variable {a b : UnitSquare} {η x y : ℝ} (D : Trimmed a b η x)
include D

theorem heights (between : y ∈ uIcc (face a (1 / 2) x) (face b (-(1 / 2)) x)) :
    |y - a.center.2 - 1 / 2| ≤ η / 8 ∧ |y - b.center.2 + 1 / 2| ≤ η / 8 := by
  have l := abs_le.mp (face_error D.small D.lower
    (by norm_num : |(1 / 2 : ℝ)| ≤ 1 / 2) (D.xa.trans (by linarith [D.pos])))
  have u := abs_le.mp (face_error D.small D.upper
    (by norm_num : |-(1 / 2 : ℝ)| ≤ 1 / 2) (D.xb.trans (by linarith [D.pos])))
  have v := abs_le.mp D.pitch
  rcases mem_uIcc.mp between with h | h <;> constructor <;> apply abs_le.mpr <;>
    constructor <;> linarith only [D.lower, D.upper, D.pos, l, u, v, h.1, h.2]

/-- With the faces in reverse order every intervening point belongs to
both open tiles. This also applies to a covering. -/
theorem overlap (lo : face b (-(1 / 2)) x < y) (hi : y < face a (1 / 2) x) :
    (x, y) ∈ a.openTile ∧ (x, y) ∈ b.openTile := by
  obtain ⟨u, v⟩ := D.heights (mem_uIcc.mpr (Or.inr ⟨lo.le, hi.le⟩))
  have first := abs_le.mp u
  have second := abs_le.mp v
  have pe := D.pos
  have sm := D.small
  have al := face_error sm D.lower (by norm_num : |-(1 / 2 : ℝ)| ≤ 1 / 2)
    (D.xa.trans (by linarith))
  have bu := face_error sm D.upper (by norm_num : |(1 / 2 : ℝ)| ≤ 1 / 2)
    (D.xb.trans (by linarith))
  have low {q : UnitSquare} (tilt : |q.angle| ≤ η / 64) {e : ℝ} (h : face q e x < y) :
      e < (q.coord (x, y)).2 := by
    rw [← sub_pos, face_normal sm tilt]
    exact mul_pos (by linarith [face_cos sm tilt]) (sub_pos.mpr h)
  have high {q : UnitSquare} (tilt : |q.angle| ≤ η / 64) {e : ℝ} (h : y < face q e x) :
      (q.coord (x, y)).2 < e := by
    rw [← sub_neg, face_normal sm tilt]
    exact mul_neg_of_pos_of_neg (by linarith [face_cos sm tilt]) (sub_neg.mpr h)
  constructor
  · exact ⟨abs_lt.mp (face_tangent pe D.lower D.xa
      (abs_le.mpr (by constructor <;> linarith))),
      low D.lower (by linarith [abs_le.mp al, D.lower]), high D.lower hi⟩
  exact ⟨abs_lt.mp (face_tangent pe D.upper D.xb
    (abs_le.mpr (by constructor <;> linarith))),
    low D.upper lo, high D.upper (by linarith [abs_le.mp bu, D.upper])⟩

theorem order (hd : Disjoint a.openTile b.openTile) :
    face a (1 / 2) x ≤ face b (-(1 / 2)) x := by
  by_contra! bad
  obtain ⟨y, lo, hi⟩ := exists_between bad
  exact (disjoint_left.mp hd (D.overlap lo hi).1 (D.overlap lo hi).2).elim

theorem gap (lo : face a (1 / 2) x < y) (hi : y < face b (-(1 / 2)) x) :
    InteriorGap a b η (x, y) ∧ (x, y) ∉ a.closedTile ∧ (x, y) ∉ b.closedTile := by
  obtain ⟨u, v⟩ := D.heights (mem_uIcc.mpr (Or.inl ⟨lo.le, hi.le⟩))
  have tilt (q : UnitSquare) (h : |q.angle| ≤ η / 64) : q.inclination ≤ η / 16 := by
    rw [UnitSquare.inclination_eq_orientationDist]
    apply (orientationDist_le_abs_sub _ _).trans
    rw [sub_zero]; linarith [D.pos]
  refine ⟨⟨D.pos, D.small, tilt a D.lower, tilt b D.upper, D.xa, D.xb, u, v⟩, ?_, ?_⟩
  · intro ha
    have h := sub_nonpos.mpr ha.2.2
    rw [face_normal D.small D.lower] at h
    exact h.not_gt (mul_pos (by linarith [face_cos D.small D.lower]) (sub_pos.mpr lo))
  intro hb
  have h := sub_nonneg.mpr hb.2.1
  rw [face_normal D.small D.upper] at h
  exact h.not_gt (mul_neg_of_pos_of_neg (by linarith [face_cos D.small D.upper])
    (sub_neg.mpr hi))

end Trimmed

end SquarePacking.WastedSpace.SharpWaste.Charging
