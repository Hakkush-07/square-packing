module

public import SquarePacking.CubePacking.SideThree.Patch.Vertices
import Mathlib.Data.Fin.Tuple.Sort

/-! # From the patch vertices to the three full faces -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Seventeen.Patch

open TwentyTwo Nineteen

private theorem between {a b c t : ℝ} (ht : t ∈ Set.Icc (1 / 2 : ℝ) (31 / 40))
    (ha : |a + b * (c - 1 / 2)| ≤ 1 / 2)
    (hb : |a + b * (c - 31 / 40)| ≤ 1 / 2) :
    |a + b * (c - t)| ≤ 1 / 2 := by
  rw [abs_le] at ha hb ⊢
  rcases le_total 0 b with h | h
  · constructor <;> linarith only [ha.2, hb.1, mul_le_mul_of_nonneg_left ht.1 h,
      mul_le_mul_of_nonneg_left ht.2 h]
  · constructor <;> linarith only [ha.1, hb.2, mul_le_mul_of_nonpos_left ht.1 h,
      mul_le_mul_of_nonpos_left ht.2 h]

variable {R : Mat} {x y z : ℝ}

theorem segment {t : ℝ} (ht : t ∈ Set.Icc (1 / 2 : ℝ) (31 / 40))
    (ha : Inside R x y (z - 1 / 2)) (hb : Inside R x y (z - 31 / 40)) :
    Inside R x y (z - t) :=
  fun j => between ht (ha j) (hb j)

theorem Window.face (h : Window R x y z) (ob : ObliqueTest) (tr : TriangleTest)
    {b c : ℝ} (hb : b ∈ Set.Icc (1 / 2 : ℝ) (31 / 40)) (hc : c ∈ Set.Icc (1 / 2 : ℝ) (31 / 40)) :
    Inside R (x - 1 / 2) (y - b) (z - c) := by
  apply segment hc
  · exact inside_yz.mp (segment hb h.yz_swap.base h.yz_swap.single)
  · exact inside_yz.mp (segment hb (inside_yz.mpr h.single) (inside_yz.mpr (h.pair ob tr)))

theorem Window.patch (h : Window R x y z) (ob : ObliqueTest) (tr : TriangleTest)
    {a b c : ℝ} (ha : a ∈ Set.Icc (1 / 2 : ℝ) (31 / 40))
    (hb : b ∈ Set.Icc (1 / 2 : ℝ) (31 / 40)) (hc : c ∈ Set.Icc (1 / 2 : ℝ) (31 / 40))
    (hf : a = 1 / 2 ∨ b = 1 / 2 ∨ c = 1 / 2) :
    Inside R (x - a) (y - b) (z - c) := by
  rcases hf with rfl | rfl | rfl
  · exact h.face ob tr hb hc
  · exact inside_xy.mp (h.xy_swap.face ob tr ha hc)
  · exact inside_yz.mp (inside_xy.mp (h.yz_swap.xy_swap.face ob tr ha hb))

theorem corner_chart {q : UnitCube} {v : Vertex} (h : cornerRegion q v) :
    ∃ C : Chart q, C.v = v := by
  have pos (i : Direction) : radial v q.center i = |q.center i - 3 / 2| := by
    have hi := h.1 i
    unfold radial sign
    unfold sign at hi
    split_ifs at hi ⊢
    · rw [one_mul] at hi ⊢
      exact (abs_of_nonneg hi).symm
    · rw [neg_one_mul] at hi ⊢
      exact (abs_of_nonpos (by linarith)).symm
  exact ⟨⟨Tuple.sortDesc (radial v q.center), v, pos, Tuple.antitone_sortDesc _⟩, rfl⟩

theorem cover (ob : ObliqueTest) (tr : TriangleTest) {q : UnitCube} {v : Vertex}
    (hq : q.closedTile ⊆ container 3) (hn : mids q = ∅) (h : cornerRegion q v) :
    patch v ⊆ q.closedTile := by
  obtain ⟨C, rfl⟩ := corner_chart h
  have w := window C hq hn h
  rintro a ⟨ha, i, hi⟩
  apply C.mem
  apply w.patch ob tr (ha _) (ha _) (ha _)
  obtain ⟨j, rfl⟩ := C.p.surjective i
  fin_cases j
  · exact .inl hi
  · exact .inr (.inl hi)
  · exact .inr (.inr hi)

end SquarePacking.CubePacking.Seventeen.Patch
