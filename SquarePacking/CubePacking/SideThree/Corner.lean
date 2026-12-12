module

public import SquarePacking.CubePacking.SideThree.Coordinates
public import SquarePacking.CubePacking.Geometry.Diamond

/-! # Three shifted marks for an outer tile missing the edge midpoints -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Seventeen

open TwentyTwo Nineteen

/-- The four missed edge midpoints on the near face perpendicular to the first axis. -/
structure MissEdges (R : Mat) (x y z : ℝ) : Prop where
  yp : ¬Inside R (x - 1 / 2) (y - 1 / 2) z
  ym : ¬Inside R (x - 1 / 2) (y + 1 / 2) z
  zp : ¬Inside R (x - 1 / 2) y (z - 1 / 2)
  zm : ¬Inside R (x - 1 / 2) y (z + 1 / 2)

@[simp] theorem radial_edge_flip (v : Vertex) (k i j : Direction) :
    radial v (edgePoint (edge (other v k) i)) j =
      if j = i then 0 else if j = k then -(1 / 2) else 1 / 2 := by
  have h : ∀ v k i j, along (edge (other v k) i) = i ∧
      (j ≠ i → (base (edge (other v k) i)).val.testBit j.val =
        if j = k then !(v.val.testBit j.val) else v.val.testBit j.val) := by decide +kernel
  simp only [radial, edgePoint, (h v k i j).1]
  by_cases he : j = i
  · simp [he]
  · simp only [sign, (h v k i j).2 he, ite_eq_right he]
    by_cases hj : j = k <;> cases v.val.testBit j.val <;> norm_num [hj]

theorem Chart.miss_edges {q : UnitCube} (C : Chart q)
    (miss : ∀ u i, i ≠ C.p 0 → side u (C.p 0) = side C.v (C.p 0) →
      edgePoint (edge u i) ∉ q.closedTile) : MissEdges C.matrix C.x C.y C.z := by
  have keep : ∀ u i j, i ≠ j → side (other u i) j = side u j := by decide +kernel
  have h₁ : C.p 1 ≠ C.p 0 := C.p.injective.ne (by decide)
  have h₂ : C.p 2 ≠ C.p 0 := C.p.injective.ne (by decide)
  constructor
  · intro h
    apply miss C.v _ h₂ rfl
    apply C.mem
    simpa using h
  · intro h
    apply miss _ _ h₂ (keep _ _ _ h₁)
    apply C.mem
    simpa [sub_neg_eq_add] using h
  · intro h
    apply miss C.v _ h₁ rfl
    apply C.mem
    simpa using h
  · intro h
    apply miss _ _ h₁ (keep _ _ _ h₂)
    apply C.mem
    simpa [sub_neg_eq_add] using h

/-- If just one centre coordinate is large, the other two are both at least 0.37. -/
theorem Ordered.corner_lower {R : Mat} {x y z : ℝ} (o : Ordered R x y z)
    (hx : 1 / 2 ≤ x) (hy : y ≤ 1 / 2) (m : MissEdges R x y z) : 37 / 100 ≤ z := by
  have hu : x - 1 / 2 ≤ margin R 0 := by linarith only [o.wallX]
  have hs : 1 / 2 < y + z := by
    by_contra! h
    exact (diamond_edges o.frame (sub_nonneg.mpr hx) hu o.pos o.zy h).elim m.yp
      (fun e => e.elim m.zm (fun e => e.elim m.zp m.ym))
  have hd : (393 / 1000 : ℝ) ^ 2 < (y - 1 / 2) ^ 2 + z ^ 2 :=
    lt_of_not_ge fun h => m.yp (inside_disk_393 o.frame
      (by rwa [abs_of_nonneg (sub_nonneg.mpr hx)]) h)
  by_contra! hn
  rcases le_total z (1 / 4) with hz | hz
  · nlinarith only [hd, pow_le_pow_left₀ o.pos hz 2, sq_within (x := y - 1 / 2)
      (r := 1 / 4) (by linarith) (by linarith)]
  have he := pow_le_pow_left₀ (sub_nonneg.mpr hy) (sub_le_sub_left o.zy (1 / 2)) 2
  nlinarith only [hd, he, mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hn.le), hn]

theorem Ordered.corner_triple {R : Mat} {x y z : ℝ} (o : Ordered R x y z)
    (hx : 1 / 2 ≤ x) (m : MissEdges R x y z) :
    OtherShifts R x y z ∧ Inside R (x - 3 / 5) (y - 3 / 5) (z - 1 / 2) := by
  have hu : |x - 1 / 2| ≤ margin R 0 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx)]
    linarith only [o.wallX]
  have hu' := offset_six o.frame hx o.wallX
  rcases le_total (1 / 2) y with hy | hy
  · refine ⟨(o.high_pair hy).resolve_left m.yp, ?_⟩
    have hv := offset_six o.frame hy o.wallY
    rcases le_total (1 / 2) z with hz | hz
    · apply inside_inner o.frame hu' hv
      rw [abs_of_nonneg (sub_nonneg.mpr hz)]
      linarith only [o.wallZ]
    have hl : 3 / 10 < z := by
      by_contra! h
      apply m.yp
      apply boxZ o.frame hu _ (by rwa [abs_of_nonneg o.pos])
      rw [abs_of_nonneg (sub_nonneg.mpr hy)]
      linarith only [o.wallY]
    apply boxZ o.frame hu' hv
    rw [abs_le]
    constructor <;> linarith
  have hz := o.corner_lower hx hy m
  have hv := sq_within (x := y - 3 / 5) (r := 23 / 100) (by linarith [o.zy]) (by linarith)
  have hw := sq_within (x := z - 3 / 5) (r := 23 / 100) (by linarith) (by linarith [o.zy])
  refine ⟨⟨inside_disk_393 o.frame hu (by linarith), inside_disk_393 o.frame hu' ?_⟩,
    inside_disk_393 o.frame hu' ?_⟩
  · linarith only [hw, sq_within (x := y - 1 / 2) (r := 13 / 100)
      (by linarith [o.zy]) (by linarith)]
  · linarith only [hv, sq_within (x := z - 1 / 2) (r := 13 / 100)
      (by linarith) (by linarith [o.zy])]

theorem Chart.corner {q : UnitCube} (C : Chart q) (hq : q.closedTile ⊆ container 3)
    (hn : MissEdges C.matrix C.x C.y C.z) (hx : 1 / 2 ≤ C.x) :
    tripleAt q C.v ∧ cornerRegion q C.v := by
  obtain ⟨⟨ha, hb⟩, hc⟩ := (C.ordered hq).corner_triple hx hn
  refine ⟨?_, fun i => (abs_nonneg _).trans_eq (C.positive i).symm, C.p 0, hx⟩
  intro i
  obtain ⟨k, rfl⟩ := C.p.surjective i
  apply C.mem
  fin_cases k
  · simpa using ha
  · simpa using hb
  · simpa using hc

end SquarePacking.CubePacking.Seventeen
