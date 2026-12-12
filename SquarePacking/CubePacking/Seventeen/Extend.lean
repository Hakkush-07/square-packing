module

public import SquarePacking.CubePacking.Seventeen.Owners
public import SquarePacking.CubePacking.SideThree.Patch.Cover
public import SquarePacking.CubePacking.SideThree.Patch.Long

/-! # A corner tile missing a fifth point contains the extended tip -/

@[expose] public section
noncomputable section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen

open TwentyTwo Patch

theorem radial_fifth (s : View) (v : Vertex) (i k : Direction) :
    radial (cornerAt s v) (fifth s v i) k = if k = permute s i then 1 / 5 else 1 / 2 := by
  by_cases he : k = permute s i
  · simp only [radial, fifth, he, ↓reduceIte, sign]
    split <;> ring
  · unfold fifth midpoint
    rw [edgeAt_eq]
    change sign _ _ * ((if _ then _ else _) - 3 / 2) = _
    rw [ite_eq_right he, ite_eq_right he]
    simpa only [radial, ite_eq_right he] using radial_edge (cornerAt s v) (permute s i) k

/-- Move the longitudinal axis to the last position and apply the long chord. -/
theorem Patch.Window.extend_at [Patch.Oblique.Certificate]
    {R : Mat} {x y z : ℝ} (h : Window R x y z)
    (k : Direction) (hn : ¬Inside R (x - if 0 = k then 1 / 5 else 1 / 2)
      (y - if 1 = k then 1 / 5 else 1 / 2) (z - if 2 = k then 1 / 5 else 1 / 2)) :
    Inside R (x - if 0 = k then 257 / 250 else 1 / 2)
      (y - if 1 = k then 257 / 250 else 1 / 2) (z - if 2 = k then 257 / 250 else 1 / 2) := by
  fin_cases k
  · exact inside_xy.mp (inside_yz.mp (h.xy_swap.yz_swap.extension
      (fun t => hn (inside_xy.mp (inside_yz.mp t)))))
  · exact inside_yz.mp (h.yz_swap.extension (fun t => hn (inside_yz.mp t)))
  · exact h.extension hn

theorem extendCorner [Patch.Oblique.Certificate]
    (s : View) (v : Vertex) (j : Direction) (q : UnitCube)
    (hq : q.closedTile ⊆ container 3) (hn : mids q = ∅) (h : AtSlot q (some (cornerAt s v)))
    (hf : fifth s v j ∉ q.closedTile) : probe s v j (66 / 125) ∈ q.closedTile := by
  obtain ⟨C,he⟩ := corner_chart h.2
  have w := window C hq hn (by rw [he]; exact h.2)
  obtain ⟨k,hk⟩ := C.p.surjective (permute s j)
  apply C.mem
  have hm := w.extend_at k (by
    intro t
    apply hf
    apply C.mem
    simpa only [he, radial_fifth, ← hk, Equiv.apply_eq_iff_eq] using t)
  simpa only [he, radial_probe, ← hk, Equiv.apply_eq_iff_eq,
    show (1 / 2 : ℝ) + 66 / 125 = 257 / 250 by norm_num] using hm

end SquarePacking.CubePacking.Seventeen
