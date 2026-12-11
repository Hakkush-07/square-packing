module

public import SquarePacking.CubePacking.Asymptotics.JunctionClassification
public import SquarePacking.HypercubePacking.FaceSections

/-! # Junctions of physical unit cubes

The signs of the active face inequalities at a point determine the local
octants of each incident tile. The octant classification applies at every
point where the packing covers a neighborhood. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped RealInnerProductSpace Topology

namespace SquarePacking.HypercubePacking
namespace UnitCube

/-- Both unit representatives of each of the three unoriented axes. -/
def orientationAxes (q : UnitCube 3) : Set Junction.Space :=
  {v | ∃ j, Junction.Parallel v (q.faceNormal j)}

/-- Directions in which every sufficiently small positive step from p stays in the tile. -/
def tangentDirections (q : UnitCube 3) (p : Point 3) : Set Junction.Space :=
  {v | ∀ᶠ t : ℝ in 𝓝[>] 0, p + t • v.ofLp ∈ q.closedTile}

end UnitCube
namespace Junction

private def signedFrame (q : UnitCube 3) (s : Fin 3 → Bool) : Frame := .ofRepr
  (q.orientation.symm.trans (LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if s i then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ))

private theorem signed_inner (q : UnitCube 3) (s : Fin 3 → Bool) (i : Fin 3) (v : Space) :
    ⟪signedFrame q s i, v⟫ = if s i then q.orientation.symm v i else -q.orientation.symm v i := by
  rw [← OrthonormalBasis.repr_apply_apply]
  change (if s i then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ)
    (q.orientation.symm v i) = _
  split <;> rfl

private theorem signed_axis (q : UnitCube 3) (s : Fin 3 → Bool) (j : Fin 3) :
    Parallel (signedFrame q s j) (q.faceNormal j) := by
  have hu := (signedFrame q s).norm_eq_one j
  have hv : ‖q.faceNormal j‖ = 1 := by simp [UnitCube.faceNormal]
  have h := signed_inner q s j (q.faceNormal j)
  cases he : s j
  · exact Or.inr ((inner_eq_neg_one_iff_of_norm_eq_one hu hv).mp
      (by simpa [he, UnitCube.faceNormal] using h))
  · exact Or.inl ((inner_eq_one_iff_of_norm_eq_one hu hv).mp
      (by simpa [he, UnitCube.faceNormal] using h))

private theorem signed_axes (q : UnitCube 3) (s : Fin 3 → Bool) :
    axes (signedFrame q s) = q.orientationAxes := by
  ext v
  constructor <;> rintro ⟨j, h⟩
  · exact ⟨j, h.trans (signed_axis q s j)⟩
  · exact ⟨j, h.trans (signed_axis q s j).symm⟩

private theorem eventually_affine_le (a z b : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (a + t * z ≤ b ↔ a ≤ b ∧ (a = b → z ≤ 0)) := by
  have ht : Tendsto (fun t : ℝ => a + t * z) (𝓝[>] 0) (𝓝 a) := by
    have hc : Continuous (fun t : ℝ => a + t * z) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rcases lt_trichotomy a b with h | rfl | h
  · filter_upwards [ht.eventually_lt_const h] with t ht'
    simp [ht'.le, h.le, h.ne]
  · have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    filter_upwards [hp] with t hpos
    simp only [add_le_iff_nonpos_right, le_refl, true_implies, true_and]
    exact ⟨fun h => nonpos_of_mul_nonpos_right h hpos, mul_nonpos_of_nonneg_of_nonpos hpos.le⟩
  · filter_upwards [ht.eventually_const_lt h] with t ht'
    simp [not_le.mpr h, not_le.mpr ht']

private def inward (q : UnitCube 3) (p : Point 3) (v : Space) : Prop :=
  p ∈ q.closedTile ∧ ∀ j, (q.coord p j = -(1 / 2) → 0 ≤ q.orientation.symm v j) ∧
    (q.coord p j = 1 / 2 → q.orientation.symm v j ≤ 0)

private theorem step_coord (q : UnitCube 3) (p : Point 3) (v : Space) (t : ℝ) (j : Fin 3) :
    q.coord (p + t • v.ofLp) j = q.coord p j + t * q.orientation.symm v j := by
  rw [q.coord_add_smul]
  rfl

private theorem eventually_step_iff (q : UnitCube 3) (p : Point 3) (v : Space) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (p + t • v.ofLp ∈ q.closedTile ↔ inward q p v) := by
  have h (j : Fin 3) := (eventually_affine_le (q.coord p j) (q.orientation.symm v j) (1 / 2)).and
    (eventually_affine_le (-q.coord p j) (-q.orientation.symm v j) (1 / 2))
  filter_upwards [eventually_all.mpr h] with t ht
  simp only [UnitCube.mem_closedTile, abs_le, step_coord, inward]
  have H (j) := ht j
  constructor
  · intro hstep
    have hh (j) := (H j).1.mp (hstep j).2
    have hl (j) := (H j).2.mp (by linarith only [(hstep j).1])
    exact ⟨fun j => ⟨by linarith only [(hl j).1], (hh j).1⟩,
      fun j => ⟨fun hj => by linarith only [(hl j).2 (by linarith only [hj])], (hh j).2⟩⟩
  · rintro ⟨hp, hd⟩ j
    refine ⟨?_, (H j).1.mpr ⟨(hp j).2, (hd j).2⟩⟩
    have hl := (H j).2.mpr ⟨by linarith only [(hp j).1],
      fun he => by linarith only [(hd j).1 (by linarith only [he])]⟩
    linarith only [hl]

private theorem mem_tangent_iff (q : UnitCube 3) (p : Point 3) (v : Space) :
    v ∈ q.tangentDirections p ↔ inward q p v :=
  (eventually_congr (eventually_step_iff q p v)).trans eventually_const

theorem incident_of_tangent {q : UnitCube 3} {p : Point 3} {v : Space}
    (hv : v ∈ q.tangentDirections p) : p ∈ q.closedTile := ((mem_tangent_iff q p v).mp hv).1

private def compatible (q : UnitCube 3) (p : Point 3) (s : Fin 3 → Bool) : Prop :=
  p ∈ q.closedTile ∧ ∀ j, if s j then q.coord p j < 1 / 2 else -(1 / 2) < q.coord p j

private theorem tangent_iff_octant (q : UnitCube 3) (p : Point 3) (v : Space) :
    v ∈ q.tangentDirections p ↔
      ∃ s, compatible q p s ∧ v ∈ closedOctant (signedFrame q s) := by
  rw [mem_tangent_iff]
  constructor
  · rintro ⟨hp, hd⟩
    let s (j : Fin 3) := decide (0 < q.orientation.symm v j ∨
      (q.orientation.symm v j = 0 ∧ q.coord p j < 1 / 2))
    have hlim (j) := abs_le.mp (UnitCube.mem_closedTile.mp hp j)
    refine ⟨s, ⟨hp, fun j => ?_⟩, fun j => ?_⟩
    · dsimp only [s]
      split_ifs with h
      · simp only [decide_eq_true_eq] at h
        rcases h with h | h
        · exact lt_of_le_of_ne (hlim j).2 (fun he => h.not_ge ((hd j).2 he))
        · exact h.2
      · simp only [decide_eq_true_eq] at h
        apply lt_of_le_of_ne (hlim j).1
        intro he
        have hz := (hd j).1 he.symm
        rcases eq_or_lt_of_le hz with hz | hz
        · exact h (Or.inr ⟨hz.symm, by linarith only [he]⟩)
        · exact h (Or.inl hz)
    · rw [signed_inner]
      dsimp only [s]
      split_ifs with h
      · simp only [decide_eq_true_eq] at h
        rcases h with h | h
        · exact h.le
        · exact h.1.ge
      · simp only [decide_eq_true_eq] at h
        exact neg_nonneg.mpr (le_of_not_gt fun hz => h (Or.inl hz))
  · rintro ⟨s, ⟨hp, hc⟩, hv⟩
    refine ⟨hp, fun j => ?_⟩
    have hs := hc j
    have hh := hv j
    rw [signed_inner] at hh
    cases he : s j <;> simp [he] at hh hs <;> constructor <;> intro h <;> linarith

private theorem eventually_step_open {q : UnitCube 3} {p : Point 3} {s : Fin 3 → Bool} {v : Space}
    (hc : compatible q p s) (hv : v ∈ openOctant (signedFrame q s)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, p + t • v.ofLp ∈ q.openTile := by
  have hf (j : Fin 3) : Tendsto (fun t : ℝ => q.coord p j + t * q.orientation.symm v j)
      (𝓝[>] 0) (𝓝 (q.coord p j)) := by
    have h : Continuous (fun t : ℝ => q.coord p j + t * q.orientation.symm v j) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  simp only [UnitCube.mem_openTile, abs_lt, step_coord]
  apply eventually_all.mpr
  intro j
  have h := hc.2 j
  have hz := hv j
  have hlim := abs_le.mp (UnitCube.mem_closedTile.mp hc.1 j)
  rw [signed_inner] at hz
  cases he : s j
  · simp only [he, Bool.false_eq_true, ↓reduceIte, Left.neg_pos_iff] at h hz
    filter_upwards [hp, (hf j).eventually_const_lt h] with t ht h'
    exact ⟨h', by linarith only [hlim.2, mul_neg_of_pos_of_neg ht hz]⟩
  · simp only [he, ↓reduceIte] at h hz
    filter_upwards [hp, (hf j).eventually_lt_const h] with t ht h'
    exact ⟨by linarith only [hlim.1, mul_pos ht hz], h'⟩

private abbrev Label {ι : Type*} (q : ι → UnitCube 3) (p : Point 3) :=
  {is : ι × (Fin 3 → Bool) // compatible (q is.1) p is.2}

private def basisAt {ι : Type*} {q : ι → UnitCube 3} {p : Point 3} (a : Label q p) : Frame :=
  signedFrame (q a.val.1) a.val.2

private theorem label_of_incident {ι : Type*} {q : ι → UnitCube 3} {p : Point 3}
    {i : ι} (hp : p ∈ (q i).closedTile) : ∃ a : Label q p, a.val.1 = i := by
  have h : 0 ∈ (q i).tangentDirections p := by
    rw [mem_tangent_iff]
    exact ⟨hp, fun _ => by simp⟩
  obtain ⟨s, hs, _⟩ := (tangent_iff_octant _ _ _).mp h
  exact ⟨⟨(i, s), hs⟩, rfl⟩

private theorem octant_tiling {ι : Type*} [Finite ι] (q : ι → UnitCube 3) (p : Point 3)
    (hd : Pairwise fun i j => Disjoint (q i).openTile (q j).openTile)
    (hc : (⋃ i, (q i).closedTile) ∈ 𝓝 p) : Tiling (basisAt (q := q) (p := p)) := by
  classical
  constructor
  · intro v
    have hcont : Continuous (fun t : ℝ => p + t • v.ofLp) := by fun_prop
    have ht : Tendsto (fun t : ℝ => p + t • v.ofLp) (𝓝[>] 0) (𝓝 p) := by
      simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hm : ∀ᶠ t : ℝ in 𝓝[>] 0, p + t • v.ofLp ∈ ⋃ i, (q i).closedTile := ht hc
    obtain ⟨t, hmem, hf⟩ := (hm.and (eventually_all.mpr fun i =>
      eventually_step_iff (q i) p v)).exists
    obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
    obtain ⟨s, hs, hv⟩ := (tangent_iff_octant _ _ _).mp ((mem_tangent_iff _ _ _).mpr ((hf i).mp hi))
    exact ⟨⟨(i, s), hs⟩, hv⟩
  · rintro ⟨⟨i, s⟩, hs⟩ ⟨⟨j, r⟩, hr⟩ hne
    apply disjoint_left.mpr
    intro v hv hv'
    by_cases h : i = j
    · subst j
      have he : s = r := by
        funext l
        have h₁ := hv l
        have h₂ := hv' l
        change 0 < ⟪signedFrame (q i) s l, v⟫ at h₁
        change 0 < ⟪signedFrame (q i) r l, v⟫ at h₂
        rw [signed_inner] at h₁ h₂
        cases e : s l <;> cases e' : r l <;> simp_all <;> linarith
      exact hne (Subtype.ext (by simp [he]))
    · obtain ⟨t, ht, ht'⟩ := ((eventually_step_open hs hv).and (eventually_step_open hr hv')).exists
      exact disjoint_left.mp (hd h) ht ht'

/-- The physical tangent directions of the incident tiles with the specified frame. -/
def tileRegion {ι : Type*} (q : ι → UnitCube 3) (p : Point 3) (A : Set Space) : Set Space :=
  ⋃ i : {i // (q i).orientationAxes = A}, (q i.val).tangentDirections p

private theorem frameRegion_eq_tiles {ι : Type*} (q : ι → UnitCube 3) (p : Point 3)
    (A : Set Space) :
    frameRegion (basisAt (q := q) (p := p)) A = tileRegion q p A := by
  ext v
  constructor
  · intro h
    obtain ⟨⟨⟨⟨i, s⟩, hs⟩, hA⟩, hv⟩ := mem_iUnion.mp h
    have he : (q i).orientationAxes = A := (signed_axes (q i) s).symm.trans hA
    exact mem_iUnion.mpr ⟨⟨i, he⟩, (tangent_iff_octant _ _ _).mpr ⟨s, hs, hv⟩⟩
  · intro h
    obtain ⟨⟨i, hi⟩, ht⟩ := mem_iUnion.mp h
    obtain ⟨s, hs, hv⟩ := (tangent_iff_octant _ _ _).mp ht
    exact mem_iUnion.mpr ⟨⟨⟨(i, s), hs⟩, (signed_axes _ _).trans hi⟩, hv⟩

/-- Lemma 2.1 of the cubic manuscript for an actual finite local tiling. The
two orientation classes, when present, fill opposite tangent half-spaces. -/
theorem classify_cube_junction {ι : Type*} [Finite ι] (q : ι → UnitCube 3) (p : Point 3)
    (hd : Pairwise fun i j => Disjoint (q i).openTile (q j).openTile)
    (hc : (⋃ i, (q i).closedTile) ∈ 𝓝 p) {a : ι} (ha : p ∈ (q a).closedTile) :
    (∀ c, p ∈ (q c).closedTile → (q c).orientationAxes = (q a).orientationAxes) ∨
    ∃ b v, p ∈ (q b).closedTile ∧ (q a).orientationAxes ≠ (q b).orientationAxes ∧
      v ∈ (q a).orientationAxes ∧ v ∈ (q b).orientationAxes ∧
      (∀ c, p ∈ (q c).closedTile →
        (q c).orientationAxes = (q a).orientationAxes ∨
          (q c).orientationAxes = (q b).orientationAxes) ∧
      tileRegion q p (q a).orientationAxes = {x | 0 ≤ ⟪v, x⟫} ∧
      tileRegion q p (q b).orientationAxes = {x | ⟪v, x⟫ ≤ 0} := by
  obtain ⟨a', ha'⟩ := label_of_incident (q := q) ha
  have he (c : Label q p) : axes (basisAt c) = (q c.val.1).orientationAxes := signed_axes _ _
  have hA := (he a').trans (congrArg (fun i => (q i).orientationAxes) ha')
  rcases (octant_tiling q p hd hc).classify a' with h | ⟨b, i, hne, hmem, htwo, hpos, hneg⟩
  · left
    intro c hc'
    obtain ⟨c', hc'⟩ := label_of_incident (q := q) hc'
    simpa only [hA, he c', hc'] using h c'
  · right
    refine ⟨b.val.1, basisAt a' i, b.property.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [hA, he b] at hne
    · rw [← hA]
      exact axis_mem _ _
    · rwa [he b] at hmem
    · intro c hc'
      obtain ⟨c', hc'⟩ := label_of_incident (q := q) hc'
      simpa only [hA, he b, he c', hc'] using htwo c'
    · simpa only [hA, frameRegion_eq_tiles] using hpos
    · simpa only [he b, frameRegion_eq_tiles] using hneg

/-- The closed tiles carrying either sign of a given direction as a face normal. -/
def tilesWithAxis {ι : Type*} (q : ι → UnitCube 3) (v : Space) : Set (Point 3) :=
  ⋃ i : {i // v ∈ (q i).orientationAxes}, (q i.val).closedTile

theorem isClosed_tilesWithAxis {ι : Type*} [Finite ι] (q : ι → UnitCube 3) (v : Space) :
    IsClosed (tilesWithAxis q v) := isClosed_iUnion_of_finite fun i => (q i.val).isClosed_closedTile

/-- On a locally tiled neighborhood, the union of tiles carrying an axis is locally
constant along lines parallel to that axis, even at a junction of different frames. -/
theorem eventually_mem_tilesWithAxis_iff {ι : Type*} [Finite ι] (q : ι → UnitCube 3)
    (hd : Pairwise fun i j => Disjoint (q i).openTile (q j).openTile)
    {p : Point 3} (hc : (⋃ i, (q i).closedTile) ∈ 𝓝 p) (v : Space) :
    ∀ᶠ t : ℝ in 𝓝 0, p + t • v.ofLp ∈ tilesWithAxis q v ↔ p ∈ tilesWithAxis q v := by
  have hcont : Continuous (fun t : ℝ => p + t • v.ofLp) := by fun_prop
  have ht : Tendsto (fun t : ℝ => p + t • v.ofLp) (𝓝 0) (𝓝 p) := by simpa using hcont.tendsto 0
  by_cases hp : p ∈ tilesWithAxis q v
  · obtain ⟨⟨i, hi⟩, hi'⟩ := mem_iUnion.mp hp
    obtain ⟨a, ha⟩ := label_of_incident (q := q) hi'
    have he (c : Label q p) : axes (basisAt c) = (q c.val.1).orientationAxes := signed_axes _ _
    obtain ⟨j, hj⟩ : v ∈ axes (basisAt a) := by rwa [he, ha]
    have ray (u : Space) (hu : Parallel u (basisAt a j)) :
        ∀ᶠ t : ℝ in 𝓝[>] 0, p + t • u.ofLp ∈ tilesWithAxis q v := by
      have hm : u ∈ axisRegion (basisAt (q := q) (p := p)) (basisAt a j) := by
        rcases hu with rfl | rfl
        · simpa using line_mem_axisRegion (octant_tiling q p hd hc) a j 1
        · simpa using line_mem_axisRegion (octant_tiling q p hd hc) a j (-1)
      obtain ⟨⟨b, hb⟩, hcone⟩ := mem_iUnion.mp hm
      have hsv : v ∈ (q b.val.1).orientationAxes := by
        rw [← he]
        obtain ⟨l, hl⟩ := hb
        exact ⟨l, hj.trans hl⟩
      have htan := (tangent_iff_octant (q b.val.1) p u).mpr ⟨b.val.2, b.property, hcone⟩
      filter_upwards [htan] with t h
      exact mem_iUnion.mpr ⟨⟨b.val.1, hsv⟩, h⟩
    have hneg : Parallel (-v) (basisAt a j) := (show Parallel (-v) v from Or.inr rfl).trans hj
    obtain ⟨r, hr, hplus⟩ := Metric.mem_nhdsWithin_iff.mp (ray v hj)
    obtain ⟨s, hs, hminus⟩ := Metric.mem_nhdsWithin_iff.mp (ray (-v) hneg)
    refine Metric.mem_nhds_iff.mpr ⟨min r s, lt_min hr hs, fun t ht' => iff_of_true ?_ hp⟩
    have habs : |t| < min r s := by simpa [Real.dist_eq] using ht'
    rcases lt_trichotomy t 0 with h | rfl | h
    · have hm := hminus (show -t ∈ Metric.ball 0 s ∩ Ioi 0 from
        ⟨by simpa [Real.dist_eq] using (lt_min_iff.mp habs).2, neg_pos.mpr h⟩)
      simpa using hm
    · simpa using hp
    · exact hplus ⟨by simpa [Real.dist_eq] using (lt_min_iff.mp habs).1, h⟩
  · filter_upwards [ht ((isClosed_tilesWithAxis q v).isOpen_compl.mem_nhds hp)] with t h
    exact iff_of_false h hp

end Junction
end SquarePacking.HypercubePacking
