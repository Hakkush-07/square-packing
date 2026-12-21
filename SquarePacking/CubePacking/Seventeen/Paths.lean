module

public import SquarePacking.CubePacking.Seventeen.Cross

/-! # The two edge paths and the shorter cross-edge extension

For the cross test the interval program uses the line of slope -0.93 and
one extra point with slope -0.95. Both are within the shorter hull.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Seventeen

open TwentyTwo Seventeen.Normalized

def fails (R : Mat) (c : Point3) (x y z : ℝ) : Prop :=
  ∃ j, 1 / 2 < |slab R (x - c 0) (y - c 1) (z - c 2) j|

private theorem fails_iff (R : Mat) (c : Point3) (x y z : ℝ) :
    fails R c x y z ↔ ![x, y, z] ∉ tile R c := by
  simp [fails, slab, tile, Inside]

def baseHit (R : Mat) (c : Point3) : Prop :=
  ∃ x ∈ Set.Icc (0 : ℝ) (11 / 40), ∃ y ∈ Set.Icc (0 : ℝ) (11 / 40),
    ¬fails R c x y (-(1 / 2))

def extensionHit (R : Mat) (c : Point3) : Prop :=
  ∃ d ∈ Set.Icc (0 : ℝ) (11 / 40), ∃ m ∈ Set.Icc (93 / 100 : ℝ) (95 / 100),
    ¬fails R c (131 / 250 - m * d) d (-(1 / 2))

/-- Near the axis, the two smaller vertical components are at most 1/20.
Use the complementary real domain for the angular replays. -/
def Near (R : Mat) : Prop := ∃ j, ∀ i, i ≠ j → |R 2 i| ≤ 1 / 20

structure PathChecks (domain : Mat → Prop) : Prop where
  motion : ∀ R c, domain R → bounds R c → ∀ h ∈ Set.Icc (0 : ℝ) (1 / 10),
    fails R c h (2 / 25 + h / 5) (1 / 2) → fails R c (2 / 25 + h / 5) 0 (1 / 2 + h) →
    baseHit R c
  cross : ∀ R c, domain R → bounds R c → fails R c 0 (1 / 50) (1 / 2) →
    baseHit R c ∨ extensionHit R c

private theorem baseHit.intersects {R c} (h : baseHit R c) : ¬Disjoint (tile R c) bottom := by
  obtain ⟨x, hx, y, hy, hm⟩ := h
  rw [fails_iff, not_not] at hm
  exact fun hd => Set.disjoint_left.mp hd hm ⟨hx, hy, rfl⟩

def hullAt (x : ℝ) :=
  convexHull ℝ (insert (![x, 0,-(1 / 2)] : Point3) bottom)

theorem extension_subset {d m : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) (11 / 40))
    (hm : m ∈ Set.Icc (93 / 100 : ℝ) (95 / 100)) :
    ![131 / 250 - m * d, d,-(1 / 2)] ∈ hullAt (131 / 250) := by
  let a := d * 40 / 11
  let p : Point3 := ![131 / 250 - m * (11 / 40), 11 / 40,-(1 / 2)]
  let q : Point3 := ![131 / 250, 0,-(1 / 2)]
  have hp : p ∈ bottom := ⟨⟨by dsimp [p]; linarith [hm.2], by dsimp [p]; linarith [hm.1]⟩,
    ⟨by norm_num [p], le_rfl⟩, rfl⟩
  have e : ![131 / 250 - m * d, d,-(1 / 2)] = a • p + (1 - a) • q := by
    ext i
    fin_cases i <;> simp [p, q, a] <;> ring
  rw [e]
  exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ hp))
    (subset_convexHull ℝ _ (Set.mem_insert _ _)) (by unfold a; linarith [hd.1])
    (by unfold a; linarith [hd.2]) (by ring)

theorem shorter_hull : hullAt (131 / 250) ⊆ hullAt (66 / 125) := by
  let v : Point3 := ![66 / 125, 0,-(1 / 2)]
  let w : Point3 := ![0, 0,-(1 / 2)]
  have hw : w ∈ bottom := by norm_num [bottom, w]
  refine convexHull_min (Set.insert_subset ?_ ((Set.subset_insert ..).trans
    (subset_convexHull ℝ _))) (convex_convexHull ..)
  have e : ![131 / 250, 0,-(1 / 2)] = (131 / 132 : ℝ) • v + (1 / 132 : ℝ) • w := by
    ext i
    fin_cases i <;> norm_num [v, w]
  rw [e]
  exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (Set.mem_insert _ _))
    (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ hw)) (by norm_num) (by norm_num) (by norm_num)

variable (flat : PathChecks Near) (tilted : PathChecks (fun R => ¬Near R))
include flat tilted

theorem paths_motion : Normalized.Motion := by
  intro R c hb hd h hh
  by_contra! miss
  have left := (fails_iff ..).mpr miss.1
  have right := (fails_iff ..).mpr miss.2
  by_cases hf : Near R
  · exact (flat.motion R c hf hb h hh left right).intersects hd
  · exact (tilted.motion R c hf hb h hh left right).intersects hd

theorem cross196 {R c} (hb : bounds R c) (hd : Disjoint (tile R c) (hullAt (131 / 250))) :
    ![0, 1 / 50, 1 / 2] ∈ tile R c := by
  by_contra miss
  have h : baseHit R c ∨ extensionHit R c := by
    by_cases hf : Near R
    · exact flat.cross R c hf hb ((fails_iff ..).mpr miss)
    · exact tilted.cross R c hf hb ((fails_iff ..).mpr miss)
  rcases h with h | ⟨d, hd', m, hm, h⟩
  · exact h.intersects (hd.mono_right ((Set.subset_insert ..).trans (subset_convexHull ℝ _)))
  rw [fails_iff, not_not] at h
  exact Set.disjoint_left.mp hd h (extension_subset hd' hm)

theorem paths_cross : Normalized.Cross :=
  fun _ _ hb hd => cross196 flat tilted hb (hd.mono_right shorter_hull)

end SquarePacking.CubePacking.Seventeen
