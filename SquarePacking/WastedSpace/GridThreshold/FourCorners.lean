module

public import SquarePacking.WastedSpace.GridThreshold.TileDissection

/-! # Matching the four retained corners of the hole to the two overlaps -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.GridTile

private inductive Quarter | up | down | right | left
  deriving DecidableEq

private instance : Fintype Quarter :=
  ⟨{.up, .down, .right, .left}, fun i => by cases i <;> simp⟩

private def Quarter.turn : Quarter → Point → Point
  | .up, p => p
  | .down, p => -p
  | .right, p => (p.2, -p.1)
  | .left, p => (-p.2, p.1)

private def Quarter.offset : Quarter → Point
  | .up | .right => 0
  | .down => (0, 1)
  | .left => (1, 0)

private def Quarter.map (j : Quarter) (p : Point) : Point := j.offset + j.turn p

private def Quarter.inverse : Quarter → Quarter
  | .up => .up
  | .down => .down
  | .right => .left
  | .left => .right

private theorem Quarter.continuous (j : Quarter) : Continuous j.turn := by
  cases j with
  | up => exact continuous_id
  | down => exact continuous_neg
  | right => exact continuous_snd.prodMk continuous_fst.neg
  | left => exact continuous_snd.neg.prodMk continuous_fst

private def Quarter.equiv (j : Quarter) : Point ≃ₜ Point where
  toFun := j.turn
  invFun := j.inverse.turn
  left_inv := by cases j <;> intro p <;> ext <;> simp [Quarter.inverse, Quarter.turn]
  right_inv := by cases j <;> intro p <;> ext <;> simp [Quarter.inverse, Quarter.turn]
  continuous_toFun := j.continuous
  continuous_invFun := j.inverse.continuous

private theorem Quarter.preserves (j : Quarter) : MeasurePreserving j.turn volume volume := by
  have neg := Measure.measurePreserving_neg (volume : Measure ℝ)
  have id := MeasurePreserving.id (volume : Measure ℝ)
  have sw : MeasurePreserving (Prod.swap : Point → Point) volume volume :=
    Measure.measurePreserving_swap
  cases j with
  | up => exact MeasurePreserving.id volume
  | down => exact neg.prod neg
  | right => exact (id.prod neg).comp sw
  | left => exact (neg.prod id).comp sw

private def Quarter.mapEquiv (j : Quarter) : Point ≃ₜ Point :=
  j.equiv.trans (Homeomorph.addLeft j.offset)

private theorem Quarter.preserves_map (j : Quarter) : MeasurePreserving j.map volume volume := by
  have move : MeasurePreserving (fun p : Point => j.offset + p) volume volume :=
    (measurePreserving_add_left (volume : Measure ℝ) j.offset.1).prod
      (measurePreserving_add_left (volume : Measure ℝ) j.offset.2)
  exact move.comp j.preserves

private theorem Quarter.area (j : Quarter) (A : Set Point) :
    volume (j.turn '' A) = volume A := by
  rw [← j.preserves.measure_preimage_emb j.equiv.measurableEmbedding,
    Set.preimage_image_eq _ (show Function.Injective j.turn from j.equiv.injective)]

private theorem Quarter.map_area (j : Quarter) (A : Set Point) :
    volume (j.map '' A) = volume A := by
  rw [← j.preserves_map.measure_preimage_emb j.mapEquiv.measurableEmbedding,
    Set.preimage_image_eq _ (show Function.Injective j.map from j.mapEquiv.injective)]

/-- A closed rectangle in the coordinates given by the cosine and sine of the angle. -/
def closedIntrinsicBox (c s u v w t : ℝ) : Set Point :=
  (fun p : Point => (c * p.1 + s * p.2, -s * p.1 + c * p.2)) ⁻¹' (Icc u v ×ˢ Icc w t)

theorem closedIntrinsicBox_meas (c s u v w t : ℝ) :
    MeasurableSet (closedIntrinsicBox c s u v w t) :=
  (measurableSet_Icc.prod measurableSet_Icc).preimage (by fun_prop)

theorem intrinsicBox_ae_eq_closed (θ u v w t : ℝ) :
    intrinsicBox θ u v w t =ᵐ[volume] closedIntrinsicBox (Real.cos θ) (Real.sin θ) u v w t := by
  have ae := (UnitSquare.mk 0 θ).measurePreserving_coord.quasiMeasurePreserving.preimage_ae_eq
    (Measure.set_prod_ae_eq (Ioo_ae_eq_Icc (μ := volume) (a := u) (b := v))
      (Ioo_ae_eq_Icc (μ := volume) (a := w) (b := t)))
  have eqn : (UnitSquare.mk 0 θ).coord = fun p : Point =>
      (Real.cos θ * p.1 + Real.sin θ * p.2, -Real.sin θ * p.1 + Real.cos θ * p.2) := by
    funext p
    ext <;> simp [UnitSquare.coord] <;> ring
  simpa only [intrinsicBox, closedIntrinsicBox, eqn] using ae

private theorem Quarter.hole (j : Quarter) (c s a : ℝ) (p : Point) :
    j.turn p ∈ closedIntrinsicBox c s (-a) a (-a) a ↔ p ∈ closedIntrinsicBox c s (-a) a (-a) a := by
  cases j <;> simp only [Quarter.turn, closedIntrinsicBox, mem_preimage, mem_prod, mem_Icc,
    Prod.fst_neg, Prod.snd_neg] <;> constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, by constructor <;> linarith⟩

private def Quarter.target (j : Quarter) (X Y : Set Point) : Set Point :=
  match j with
  | .up | .down => X
  | .right | .left => Y

private theorem Quarter.overlap (j : Quarter) {a b c s : ℝ} (hs : a + b = s) (hc : a + 1 - b = c)
    {p : Point} (hp : p ∈ closedIntrinsicBox c s a b a (1 - b)) :
    j.map p ∈ j.target (closedIntrinsicBox c s a b a (1 - b))
      (closedIntrinsicBox c s a (1 - b) (-b) (-a)) := by
  rcases hp with ⟨⟨h₁, h₂⟩, h₃, h₄⟩
  cases j <;> simp only [Quarter.map, Quarter.offset, Quarter.turn, Quarter.target, zero_add,
    closedIntrinsicBox, mem_preimage, mem_prod, mem_Icc, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
    Prod.snd_neg] <;> exact ⟨⟨by linarith, by linarith⟩, by constructor <;> linarith⟩

private def Quarter.xEdge (xp xm yp ym : ℝ) : Quarter → ℝ
  | .up => xp
  | .down => xm
  | .right => ym
  | .left => yp

private def Quarter.yEdge (xp xm yp ym : ℝ) : Quarter → ℝ
  | .up => yp
  | .down => ym
  | .right => xp
  | .left => xm

/-- Both board-coordinate projections of the square hole have half-width `a(s+c)`. -/
theorem abs_mem_closedHole {c s a : ℝ} (hc : 0 < c) (hs : 0 < s) (hunit : c ^ 2 + s ^ 2 = 1)
    {p : Point} (hp : p ∈ closedIntrinsicBox c s (-a) a (-a) a) :
    |p.1| ≤ a * (s + c) ∧ |p.2| ≤ a * (s + c) := by
  rcases hp with ⟨⟨h₁, h₂⟩, h₃, h₄⟩
  let r := c * p.1 + s * p.2
  let t := -s * p.1 + c * p.2
  have ar : |r| ≤ a := abs_le.mpr ⟨h₁, h₂⟩
  have at' : |t| ≤ a := abs_le.mpr ⟨h₃, h₄⟩
  have xp : p.1 = c * r - s * t := by dsimp [r, t]; linear_combination -p.1 * hunit
  have yp : p.2 = s * r + c * t := by dsimp [r, t]; linear_combination -p.2 * hunit
  constructor
  · rw [xp]
    apply (abs_sub ..).trans
    rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_pos hs]
    nlinarith only [mul_le_mul_of_nonneg_left ar hc.le, mul_le_mul_of_nonneg_left at' hs.le]
  · rw [yp]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_pos hs]
    nlinarith only [mul_le_mul_of_nonneg_left ar hs.le, mul_le_mul_of_nonneg_left at' hc.le]

/-- When the central slits cover the two coordinate cores, the retained
hole has no more area than the retained overlaps. The four edge distances
describe the retained set in the half-unit neighbourhood of the hole. -/
theorem four_corner_area_le {a b c s L xp xm yp ym : ℝ} {S : Set Point}
    (hc : 0 < c) (hs : 0 < s) (hsc : s ≤ c) (hunit : c ^ 2 + s ^ 2 = 1)
    (hcs : a + 1 - b = c) (hss : a + b = s) (hL : 0 < L)
    (edge : L ≤ xp ∧ L ≤ xm ∧ L ≤ yp ∧ L ≤ ym)
    (hr : s / c * (2 * (a - c * L)) ≤ b - a)
    (ht : c / s * (2 * (a - c * L)) ≤ 1 - b - a)
    (hv : a * (s + c) + (2 * (a - c * L)) / s + (2 * (a - c * L)) / c ≤ 1 / 2)
    (width : a * (s + c) ≤ 1 / 2)
    (localMask : ∀ p : Point, |p.1| ≤ 1 / 2 → |p.2| ≤ 1 / 2 →
      (p ∈ S ↔ (xp ≤ p.1 ∨ p.1 ≤ -xm) ∧ (yp ≤ p.2 ∨ p.2 ≤ -ym)))
    (per : ∀ (i j : ℤ) (p : Point), (p.1 + i, p.2 + j) ∈ S ↔ p ∈ S) :
    let H := closedIntrinsicBox c s (-a) a (-a) a
    let X := closedIntrinsicBox c s a b a (1 - b)
    let Y := closedIntrinsicBox c s a (1 - b) (-b) (-a)
    volume (H ∩ S) ≤ volume (X ∩ S) + volume (Y ∩ S) := by
  intro H X Y
  let l := Quarter.xEdge xp xm yp ym
  let t := Quarter.yEdge xp xm yp ym
  let B (j : Quarter) := Icc (l j) (1 / 2) ×ˢ Icc (t j) (1 / 2)
  let A (j : Quarter) := B j ∩ H
  let E (j : Quarter) := B j ∩ X
  let U (j : Quarter) := j.turn '' A j
  let V (j : Quarter) := j.map '' E j
  obtain ⟨hxp, hxm, hyp, hym⟩ := edge
  have hl (j : Quarter) : L ≤ l j := by cases j <;> assumption
  have hte (j : Quarter) : L ≤ t j := by cases j <;> assumption
  have budget (j : Quarter) : volume (U j) ≤ volume (V j) := by
    rw [show volume (U j) = _ from j.area (A j), show volume (V j) = _ from j.map_area (E j)]
    exact retained_corner_le_overlap hc hs hsc hunit (hl j) (hte j) hr ht hv
  have bbox {p : Point} (hp : p ∈ H) : |p.1| ≤ 1 / 2 ∧ |p.2| ≤ 1 / 2 :=
    ⟨(abs_mem_closedHole hc hs hunit hp).1.trans width,
      (abs_mem_closedHole hc hs hunit hp).2.trans width⟩
  have inside {p : Point} (hp : p ∈ H ∩ S) : p ∈ ⋃ j, U j := by
    obtain ⟨xx, yy⟩ := bbox hp.1
    obtain ⟨hx | hx, hy | hy⟩ := (localMask p xx yy).mp hp.2
    all_goals rw [abs_le] at xx yy
    · exact mem_iUnion.mpr ⟨.up, p, ⟨⟨⟨hx, xx.2⟩, hy, yy.2⟩, hp.1⟩, rfl⟩
    · refine mem_iUnion.mpr ⟨.right, (-p.2, p.1), ⟨⟨⟨by dsimp [l, Quarter.xEdge]; linarith,
        by linarith [yy.1]⟩, hx, xx.2⟩, ?_⟩, ?_⟩
      · exact (Quarter.left.hole c s a p).mpr hp.1
      · ext <;> simp [Quarter.turn]
    · refine mem_iUnion.mpr ⟨.left, (p.2, -p.1), ⟨⟨⟨hy, yy.2⟩,
        by dsimp [t, Quarter.yEdge]; linarith, by linarith [xx.1]⟩, ?_⟩, ?_⟩
      · exact (Quarter.right.hole c s a p).mpr hp.1
      · ext <;> simp [Quarter.turn]
    · refine mem_iUnion.mpr ⟨.down, -p, ⟨⟨⟨by dsimp [l, Quarter.xEdge]; linarith,
        by dsimp; linarith [xx.1]⟩, by dsimp [t, Quarter.yEdge]; linarith,
        by dsimp; linarith [yy.1]⟩, ?_⟩, neg_neg _⟩
      exact (Quarter.down.hole c s a p).mpr hp.1
  have mask {j : Quarter} {p : Point} (hp : p ∈ B j) : j.turn p ∈ S := by
    rcases hp with ⟨⟨hx, hx'⟩, hy, hy'⟩
    have xx := (hL.trans_le (hl j)).le.trans hx
    have yy := (hL.trans_le (hte j)).le.trans hy
    cases j <;> apply (localMask _ _ _).mpr
    all_goals simp only [Quarter.turn, Prod.fst_neg, Prod.snd_neg, abs_neg, abs_of_nonneg xx,
      abs_of_nonneg yy, neg_le_neg_iff] at *
    all_goals first | assumption | exact ⟨Or.inl hx, Or.inl hy⟩ |
      exact ⟨Or.inr hx, Or.inr hy⟩ | exact ⟨Or.inl hy, Or.inr hx⟩ | exact ⟨Or.inr hy, Or.inl hx⟩
  have into (j : Quarter) : V j ⊆ j.target X Y ∩ S := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨j.overlap hss hcs hp.2, ?_⟩
    have m := mask hp.1
    cases j with
    | up | right => simpa [Quarter.map, Quarter.offset] using m
    | down =>
      change (0 + -p.1, 1 + -p.2) ∈ S
      simpa [add_comm] using (per 0 1 (-p)).mpr m
    | left => simpa [Quarter.map, Quarter.offset, Quarter.turn, add_comm] using
        (per 1 0 (-p.2, p.1)).mpr m
  have disjointPair {j k : Quarter} (sep : ∀ p ∈ E j, ∀ q ∈ E k, j.map p ≠ k.map q) :
      Disjoint (V j) (V k) := by
    rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, eqn⟩
    exact sep p hp q hq eqn.symm
  have pos {j : Quarter} {p : Point} (hp : p ∈ E j) : 0 < p.1 :=
    (hL.trans_le (hl j)).trans_le hp.1.1.1
  have vert : Disjoint (V .up) (V .down) := disjointPair fun p hp q hq eqn => by
    have h := congrArg Prod.fst eqn
    dsimp [Quarter.map, Quarter.offset, Quarter.turn] at h
    linarith only [h, pos hp, pos hq]
  have horiz : Disjoint (V .right) (V .left) := disjointPair fun p hp q hq eqn => by
    have h := congrArg Prod.snd eqn
    dsimp [Quarter.map, Quarter.offset, Quarter.turn] at h
    linarith only [h, pos hp, pos hq]
  have mv (j : Quarter) : MeasurableSet (V j) := j.mapEquiv.measurableEmbedding.measurableSet_image'
    ((measurableSet_Icc.prod measurableSet_Icc).inter (closedIntrinsicBox_meas ..))
  have Xbound : volume (V .up) + volume (V .down) ≤ volume (X ∩ S) := by
    rw [← measure_union vert (mv _)]
    exact measure_mono (union_subset (into .up) (into .down))
  have Ybound : volume (V .right) + volume (V .left) ≤ volume (Y ∩ S) := by
    rw [← measure_union horiz (mv _)]
    exact measure_mono (union_subset (into .right) (into .left))
  have incl : H ∩ S ⊆ ⋃ j, U j := fun _ hp => inside hp
  apply (measure_mono incl).trans
  apply (measure_iUnion_le U).trans
  rw [tsum_fintype]
  apply (Finset.sum_le_sum fun i _ => budget i).trans
  have enum : (Finset.univ : Finset Quarter) = {.up, .down, .right, .left} := by decide
  rw [enum]
  simpa [add_assoc] using add_le_add Xbound Ybound

end SquarePacking.WastedSpace.GridTile
