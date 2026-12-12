module

public import SquarePacking.Piercing.Grid.Planes
public import SquarePacking.Piercing.Grid.Interior
import SquarePacking.CubePacking.Geometry.FourPoints
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Choose

/-! # Piercing unit cubes by a regular grid

Order the coordinates so that the nearest grid planes within the wall margins
come first. With three such planes the inner box suffices. With two we use a
chord, with one a four-point section, and with none an interior grid cell.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing

open HypercubePacking CubePacking.TwentyTwo

namespace Grid

/-- The predicates record which signed offsets can be attained by grid planes. -/
private theorem sorted_hit {R : Mat} (hr : IsFrame R) {u : Axis → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hsort : Antitone fun i => margin R i - u i) (available : Axis → ℝ → Prop)
    (nearest : ∀ i, available i (u i))
    (next : ∀ i, ¬ u i ≤ margin R i → u i ≤ halfDiagonal / 2 ∧ available i (u i - halfDiagonal)) :
    ∃ x y z : ℝ, available 0 x ∧ available 1 y ∧ available 2 z ∧ Inside R x y z := by
  have earlier {i j : Axis} (hij : i ≤ j) (hj : u j ≤ margin R j) : u i ≤ margin R i :=
    sub_nonneg.mp ((sub_nonneg.mpr hj).trans (hsort hij))
  have bound {i : Axis} (h : u i ≤ margin R i) : |u i| ≤ margin R i := by
    rwa [abs_of_nonneg (hu i)]
  by_cases hz : u 2 ≤ margin R 2
  · have hx := earlier (by decide : (0 : Axis) ≤ 2) hz
    have hy := earlier (by decide : (1 : Axis) ≤ 2) hz
    exact ⟨_, _, _, nearest 0, nearest 1, nearest 2,
      inside_inner hr (bound hx) (bound hy) (bound hz)⟩
  obtain ⟨hzh, nz⟩ := next 2 hz
  by_cases hy : u 1 ≤ margin R 1
  · have hx := earlier (by decide : (0 : Axis) ≤ 1) hy
    have hlen : halfDiagonal ≤ sharpLength := by
      unfold halfDiagonal
      linarith only [sharp_bounds.1, root_bounds.2.1]
    rcases sharp_chord_hits hr (bound hx) (bound hy) (hu 2)
        (by linarith only [hzh, half_pos]) hlen with h | h
    · exact ⟨_, _, _, nearest 0, nearest 1, nearest 2, h⟩
    · exact ⟨_, _, _, nearest 0, nearest 1, nz, h⟩
  obtain ⟨hyh, ny⟩ := next 1 hy
  by_cases hx : u 0 ≤ margin R 0
  · rcases four_points hr (hu 0) hx (hu 1) hyh (hu 2) hzh with h | h | h | h
    · exact ⟨_, _, _, nearest 0, nearest 1, nearest 2, h⟩
    · exact ⟨_, _, _, nearest 0, ny, nearest 2, h⟩
    · exact ⟨_, _, _, nearest 0, nearest 1, nz, h⟩
    · exact ⟨_, _, _, nearest 0, ny, nz, h⟩
  obtain ⟨hxh, nx⟩ := next 0 hx
  rcases interior_rounding hr (hu 0) hxh (hu 1) hyh (hu 2) hzh with h | h | h | h
  · exact ⟨_, _, _, nearest 0, nearest 1, nearest 2, h⟩
  · exact ⟨_, _, _, nx, nearest 1, nearest 2, h⟩
  · exact ⟨_, _, _, nearest 0, ny, nearest 2, h⟩
  · exact ⟨_, _, _, nearest 0, nearest 1, nz, h⟩

/-- A grid point of the form (1 + i / √2, 1 + j / √2, 1 + k / √2) hits
each closed unit cube, including those in arbitrary orientation. -/
theorem cube_hit {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hl : L ≤ 2 + ((m : ℝ) - 1) / Real.sqrt 2)
    (q : UnitCube 3) (hq : q.closedTile ⊆ container 3 L) :
    ∃ v : Fin 3 → Fin m, mark v ∈ q.closedTile := by
  choose s u hs hu near alt using fun i => signed_axis hm hl (q.height_center_bounds hq i)
  let slack := fun i : Axis => margin q.heightRow i - u i
  let p := Tuple.sortDesc slack
  let R := signedRows q.heightRow p s
  have hr : IsFrame R := (tile_frame q).signed_permutation p hs
  have margin_eq (i : Axis) : margin R i = margin q.heightRow (p i) := by
    simp [R, margin, width, signedRows, abs_mul, hs]
  have hsort : Antitone fun i => margin R i - u (p i) := by
    simp only [margin_eq]
    exact Tuple.antitone_sortDesc slack
  let available := fun (i : Axis) (x : ℝ) =>
    ∃ j : Fin m, plane j - q.center (p i) = -s (p i) * x
  obtain ⟨x, y, z, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, hit⟩ :=
    sorted_hit hr (fun i => hu (p i)) hsort available (fun i => near (p i)) (by
      intro i h
      rw [margin_eq] at h
      exact (alt (p i)).resolve_left h)
  let v : Axis → Fin m := ![a, b, c]
  refine ⟨v ∘ p.symm, mem_of_signed_inside p s ![x, y, z] ?_ hit⟩
  intro i
  simp only [mark, Function.comp_apply, Equiv.symm_apply_apply]
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

end Grid

/-- An explicit regular grid gives the cubic piercing bound. For m = 1 the
single mark is (1,1,1) and the bound holds up to side two. -/
theorem cube_grid {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hl : L ≤ 2 + ((m : ℝ) - 1) / Real.sqrt 2) :
    ∃ S : Finset (HypercubePacking.Point 3), S.card ≤ m ^ 3 ∧
      ∀ q : UnitCube 3, q.closedTile ⊆ container 3 L → ∃ p ∈ S, p ∈ q.closedTile :=
  Grid.finite_grid (Grid.cube_hit hm hl)

end SquarePacking.Piercing
