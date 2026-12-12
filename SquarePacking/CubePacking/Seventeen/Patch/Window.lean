module

public import SquarePacking.CubePacking.Seventeen.Corner

/-! # Coordinates of an outer tile missing all the edge midpoints

After reflecting the centre into the chosen octant, these estimates hold in
any order of the axes. This lets the patch proof treat a single face at a time.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Seventeen.Patch

open TwentyTwo Nineteen

theorem margin_bounds {R : Mat} (hr : IsFrame R) (i : Axis) :
    13 / 100 ≤ margin R i ∧ margin R i ≤ 1 / 2 := by
  have hs := hr.row_sq i
  rw [Fin.sum_univ_three] at hs
  unfold margin width
  rw [Fin.sum_univ_three]
  constructor
  · nlinarith only [hs, sq_abs (R i 0), sq_abs (R i 1), sq_abs (R i 2),
      sq_nonneg (|R i 0| - 3 / 5), sq_nonneg (|R i 1| - 3 / 5), sq_nonneg (|R i 2| - 3 / 5)]
  · have h (j : Axis) : R i j ^ 2 ≤ |R i j| := by
      rw [← sq_abs]
      exact sq_le (abs_nonneg _) (hr.entry_le i j)
    linarith only [hs, h 0, h 1, h 2]

theorem half_offset {R : Mat} (hr : IsFrame R) {i : Axis} {x : ℝ}
    (hx : 37 / 100 ≤ x) (hw : x ≤ 1 / 2 + margin R i) : |x - 1 / 2| ≤ margin R i := by
  rw [abs_le]
  constructor <;> linarith only [hw, hx, (margin_bounds hr i).1]

theorem upper_offset {R : Mat} (hr : IsFrame R) {i : Axis} {x : ℝ}
    (hx : 1 / 2 ≤ x) (hw : x ≤ 1 / 2 + margin R i) :
    (x - 31 / 40) ^ 2 ≤ (11 / 40 : ℝ) ^ 2 := by
  apply sq_within <;> linarith only [hw, hx, (margin_bounds hr i).2]

/-- The second alternative is the case where at most one coordinate is small. -/
structure Window (R : Mat) (x y z : ℝ) : Prop where
  frame : IsFrame R
  wallX : x ≤ 1 / 2 + margin R 0
  wallY : y ≤ 1 / 2 + margin R 1
  wallZ : z ≤ 1 / 2 + margin R 2
  lowX : 3 / 10 ≤ x
  lowY : 3 / 10 ≤ y
  lowZ : 3 / 10 ≤ z
  large : 1 / 2 ≤ x ∨ 1 / 2 ≤ y ∨ 1 / 2 ≤ z
  range : (37 / 100 ≤ x ∧ 37 / 100 ≤ y ∧ 37 / 100 ≤ z) ∨
    (1 / 2 ≤ x ∧ 1 / 2 ≤ y) ∨ (1 / 2 ≤ x ∧ 1 / 2 ≤ z) ∨ (1 / 2 ≤ y ∧ 1 / 2 ≤ z)
  missX : ¬Inside R x (y - 1 / 2) (z - 1 / 2)
  missY : ¬Inside R (x - 1 / 2) y (z - 1 / 2)
  missZ : ¬Inside R (x - 1 / 2) (y - 1 / 2) z

theorem window {q : UnitCube} (C : Chart q) (hq : q.closedTile ⊆ container 3)
    (hn : mids q = ∅) (h : cornerRegion q C.v) : Window C.matrix C.x C.y C.z := by
  have o := C.ordered hq
  have miss (e : Edge) : edgePoint e ∉ q.closedTile := by
    intro he
    have := mem_mids.mpr he
    simp [hn] at this
  have m := C.miss_edges fun _ _ _ _ => miss _
  obtain ⟨i, hi⟩ := h.2
  obtain ⟨j, rfl⟩ := C.p.surjective i
  have hx : 1 / 2 ≤ C.x := hi.trans (C.sorted (Fin.zero_le j))
  have hz : 37 / 100 ≤ C.z ∨ (1 / 2 ≤ C.y ∧ 3 / 10 ≤ C.z) := by
    rcases le_total C.y (1 / 2) with hy | hy
    · exact .inl (o.corner_lower hx hy m)
    right
    refine ⟨hy, le_of_not_gt fun hz => m.yp ?_⟩
    exact boxZ o.frame (half_offset o.frame (by linarith) o.wallX)
      (half_offset o.frame (by linarith) o.wallY) (by rw [abs_of_nonneg o.pos]; exact hz.le)
  have hl : 3 / 10 ≤ C.z := by rcases hz with hz | ⟨_, hz⟩ <;> linarith
  refine ⟨o.frame, o.wallX, o.wallY, o.wallZ, by linarith, hl.trans o.zy, hl, .inl hx, ?_,
    fun he => miss (edge C.v (C.p 0)) (C.mem _ ?_), m.zp, m.yp⟩
  · exact hz.elim (fun t => .inl ⟨by linarith, t.trans o.zy, t⟩)
      (fun t => .inr (.inl ⟨hx, t.1⟩))
  · simpa using he

def xy (R : Mat) := R.submatrix (Equiv.swap (0 : Axis) 1) (Equiv.refl Axis)
def yz (R : Mat) := R.submatrix (Equiv.swap (1 : Axis) 2) (Equiv.refl Axis)

variable {R : Mat} {x y z : ℝ}

theorem inside_xy : Inside (xy R) y x z ↔ Inside R x y z := by
  change (∀ j, |R 1 j * y + R 0 j * x + R 2 j * z| ≤ 1 / 2) ↔ _
  simp only [Inside, add_comm (R 1 _ * y)]

theorem inside_yz : Inside (yz R) x z y ↔ Inside R x y z := by
  change (∀ j, |R 0 j * x + R 2 j * z + R 1 j * y| ≤ 1 / 2) ↔ _
  simp only [Inside, add_right_comm (R 0 _ * x)]

theorem margin_perm (p : Equiv.Perm Axis) (i : Axis) :
    margin (R.submatrix p (Equiv.refl Axis)) i = margin R (p i) := by
  rw [margin, margin, width_reindex]

theorem Window.xy_swap (h : Window R x y z) : Window (xy R) y x z := by
  refine ⟨h.frame.reindex _ _, ?_, ?_, ?_, h.lowY, h.lowX, h.lowZ, ?_, ?_,
    fun t => h.missY (inside_xy.mp t), fun t => h.missX (inside_xy.mp t),
    fun t => h.missZ (inside_xy.mp t)⟩
  · rw [xy, margin_perm]; exact h.wallY
  · rw [xy, margin_perm]; exact h.wallX
  · rw [xy, margin_perm]; exact h.wallZ
  · have := h.large; tauto
  · have := h.range; tauto

theorem Window.yz_swap (h : Window R x y z) : Window (yz R) x z y := by
  refine ⟨h.frame.reindex _ _, ?_, ?_, ?_, h.lowX, h.lowZ, h.lowY, ?_, ?_,
    fun t => h.missX (inside_yz.mp t), fun t => h.missZ (inside_yz.mp t),
    fun t => h.missY (inside_yz.mp t)⟩
  · rw [yz, margin_perm]; exact h.wallX
  · rw [yz, margin_perm]; exact h.wallZ
  · rw [yz, margin_perm]; exact h.wallY
  · have := h.large; tauto
  · have := h.range; tauto

end SquarePacking.CubePacking.Seventeen.Patch
