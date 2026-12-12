module

public import SquarePacking.CubePacking.Seventeen.Relay
public import SquarePacking.CubePacking.SideThree.LocalFrame

/-! # The extended opposite corner in edge coordinates -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Seventeen.Normalized

open TwentyTwo

variable (s : View) (v : Vertex) {i j : Direction} (ne : i ≠ j)

/-- The extra tip is in the first coordinate and the target in the second. -/
theorem cross_points :
    coords s v ne (probe s (other v i) (third i j) (66 / 125)) = ![66 / 125, 0, -(1 / 2)] ∧
    coords s v ne (beyond s v j) = ![0, 1 / 50, 1 / 2] := by
  obtain ⟨hi, hj, _⟩ := distinct ne
  constructor <;> funext k
  · fin_cases k <;> simp [coords, axes, radial_flip s v (i := i), radial_probe,
      (permute_injective s).eq_iff, hi, hi.symm, hj.symm, ne.symm]
  · fin_cases k <;> simp [coords, axes, beyond, radial_probe,
      (permute_injective s).eq_iff, hj, ne]

theorem hull :
    convexHull ℝ (insert (![66 / 125, 0, -(1 / 2)] : Point3) bottom) ⊆
      coords s v ne '' extended s (other v i) (third i j) := by
  unfold extended
  refine convexHull_min (Set.insert_subset ⟨_, subset_convexHull ℝ _ (Set.mem_insert ..),
    (cross_points s v ne).1⟩ ((square s v ne).trans (Set.image_mono
      ((Set.subset_insert ..).trans (subset_convexHull ℝ _))))) ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨_, convex_convexHull ℝ _ hx hy ha hb hab, ?_⟩
  funext k
  simp only [coords, radial, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  generalize sign _ _ = d
  generalize (![1 / 2, 1 / 2, 0] : Point3) k = t
  rw [show b = 1 - a by linarith]
  ring

/-- The real single-cube assertion in the cross-edge argument. -/
def Cross : Prop :=
  ∀ R c, bounds R c →
    Disjoint (tile R c) (convexHull ℝ (insert (![66 / 125, 0, -(1 / 2)] : Point3) bottom)) →
    ![0, 1 / 50, 1 / 2] ∈ tile R c

/-- For the cross-edge test interchange the two transverse axes. -/
theorem cross_of_normalized (cross : Cross)
    (s : View) (v : Vertex) (i j : Direction) (q : UnitCube) :
    i ≠ j → tip s v i q → Large s v i q →
    Disjoint q.closedTile (extended s (other v i) j) → beyond s v (third i j) ∈ q.closedTile := by
  intro ne ht hl hd
  obtain ⟨hi, _, he⟩ := distinct ne
  obtain ⟨hq, _, ⟨hw, _, ⟨hz, _⟩, _⟩, _⟩ := ht
  rw [← membership s v hi.symm, (cross_points s v hi.symm).2]
  apply cross _ _ (centre s v hi.symm hq hz hl hw)
  exact misses s v hi.symm (hull s v hi.symm) (by rw [he]; exact hd)

end SquarePacking.CubePacking.Seventeen.Normalized
