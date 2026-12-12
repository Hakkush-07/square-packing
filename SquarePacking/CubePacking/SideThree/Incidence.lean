module

public import SquarePacking.CubePacking.SideThree.Sorted

/-! # Incidence with the edge in the smallest centre direction -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Seventeen

open TwentyTwo Nineteen

theorem boxZ {R : Mat} (hr : IsFrame R) {u v w : ℝ}
    (hu : |u| ≤ margin R 0) (hv : |v| ≤ margin R 1) (hw : |w| ≤ 3 / 10) :
    Inside R u v w := by
  let p : Equiv.Perm Axis := Equiv.swap 1 2
  let e := Equiv.refl Axis
  have hm (i : Axis) : margin (R.submatrix p e) i = margin R (p i) := by
    rw [margin, margin, width_reindex]
  have h := inside_rectangle (hr.reindex p e) (u := u) (v := w) (w := v)
    (by rw [hm]; exact hu) hw (by rw [hm]; exact hv)
  intro j
  have h' : |R 0 j * u + R 2 j * w + R 1 j * v| ≤ 1 / 2 := h j
  rw [add_right_comm] at h'
  exact h'

/-- Besides the shift in the smallest direction, both other shifts are present. -/
def OtherShifts (R : Mat) (x y z : ℝ) :=
  Inside R (x - 1 / 2) (y - 3 / 5) (z - 3 / 5) ∧
  Inside R (x - 3 / 5) (y - 1 / 2) (z - 3 / 5)

namespace Ordered
variable {R : Mat} {x y z : ℝ} (o : Ordered R x y z)
include o

theorem high_pair (hy : 1 / 2 ≤ y) :
    Inside R (x - 1 / 2) (y - 1 / 2) z ∨ OtherShifts R x y z := by
  have hx := hy.trans o.yx
  have hu : |x - 1 / 2| ≤ margin R 0 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx)]
    linarith [o.wallX]
  have hv : |y - 1 / 2| ≤ margin R 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hy)]
    linarith [o.wallY]
  have hu' := offset_six o.frame hx o.wallX
  have hv' := offset_six o.frame hy o.wallY
  rcases le_total z (3 / 10) with hz | hz
  · exact .inl (boxZ o.frame hu hv (by rwa [abs_of_nonneg o.pos]))
  right
  rcases le_total (1 / 2) z with h | h
  · have hw := offset_six o.frame h o.wallZ
    exact ⟨inside_inner o.frame hu hv' hw, inside_inner o.frame hu' hv hw⟩
  have hw : |z - 3 / 5| ≤ 3 / 10 := by rw [abs_le]; constructor <;> linarith
  exact ⟨boxZ o.frame hu hv' hw, boxZ o.frame hu' hv hw⟩

private theorem middle_pair (hx : 1 / 2 ≤ x) (hy : y ≤ 1 / 2)
    (hm : ¬Inside R (x - 1 / 2) y z) (he : ¬Inside R (x - 1 / 2) (y - 1 / 2) z) :
    OtherShifts R x y z := by
  have hu : |x - 1 / 2| ≤ margin R 0 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx)]
    linarith [o.wallX]
  have hd := o.miss_disk hx hm
  have hd' : (393 / 1000 : ℝ) ^ 2 < (y - 1 / 2) ^ 2 + z ^ 2 :=
    lt_of_not_ge fun hn => he (inside_disk_393 o.frame hu hn)
  have hzy := pow_le_pow_left₀ o.pos o.zy 2
  have hy' : 37 / 100 ≤ y := by
    by_contra! hn
    have h : 1 / 4 ≤ y := by
      by_contra! h
      nlinarith only [hd, hzy, pow_le_pow_left₀ (o.pos.trans o.zy) h.le 2]
    nlinarith only [hd', hzy, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hn.le), hn]
  have hz : 3 / 10 ≤ z := by
    by_contra! hn
    nlinarith only [hd', sq_within (x := y - 1 / 2) (r := 13 / 100)
      (by linarith) (by linarith), pow_le_pow_left₀ o.pos hn.le 2]
  have h₁ := sq_within (x := z - 3 / 5) (r := 3 / 10) (by linarith) (by linarith [o.zy])
  refine ⟨inside_disk_393 o.frame hu ?_, inside_disk_393 o.frame
    (offset_six o.frame hx o.wallX) ?_⟩
  · linarith only [h₁, sq_within (x := y - 3 / 5) (r := 23 / 100) (by linarith) (by linarith)]
  · linarith only [h₁, sq_within (x := y - 1 / 2) (r := 13 / 100) (by linarith) (by linarith)]

/-- Missing both the face and the edge forces at least two transverse shifts.
This implication is independent of the orientation test. -/
theorem edge_or_shifts (hm : ¬Inside R (x - 1 / 2) y z) :
    Inside R (x - 1 / 2) (y - 1 / 2) z ∨ OtherShifts R x y z := by
  rcases le_total x (1 / 2) with hx | hx
  · obtain ⟨hy, _⟩ := o.inner_bounds hx hm
    left
    apply inside_ball o.frame
    have h₁ := mul_nonneg (sub_nonneg.mpr o.yx) (show 0 ≤ 1 - x - y by linarith [o.yx])
    have h₂ := mul_nonneg (sub_nonneg.mpr hy.le) (sub_nonneg.mpr (o.yx.trans hx))
    nlinarith only [h₁, h₂, pow_le_pow_left₀ o.pos o.zy 2, o.yx, hx]
  rcases le_total (1 / 2) y with hy | hy
  · exact o.high_pair hy
  exact or_iff_not_imp_left.mpr (o.middle_pair hx hy hm)

end Ordered
end SquarePacking.CubePacking.Seventeen
