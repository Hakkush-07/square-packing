module

public import SquarePacking.Finite.SevenDeletions.Rows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Line data and interval certificates

Use one tag per constant-density segment. Splitting the rows at the knots
works on both meshes. A correction can use a diameter of the certified disk,
since the test pays only when the entire disk fits in the tile.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite.SevenDeletions

open scoped NNReal
open Projection

structure Segment where
  lo : ℝ
  hi : ℝ
  height : ℝ
  vertical : Bool
  density : ℝ≥0

structure Lines where
  size : ℕ
  seg : Fin size → Segment
  shift : ℕ → Point → ℝ

namespace Lines
variable (A : Lines)

def line (i : Fin A.size) (x : ℝ) : Parameter :=
  (i.val, if (A.seg i).vertical then ((A.seg i).height, x) else (x, (A.seg i).height))

theorem embedding (i) : MeasurableEmbedding (A.line i) := by
  apply MeasurableEmbedding.prodMk_left
  cases he : (A.seg i).vertical <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact MeasurableEmbedding.id.prodMk_right _
  · exact MeasurableEmbedding.id.prodMk_left _

def weight (i : Fin A.size) : Measure ℝ :=
  (A.seg i).density • volume.restrict (Icc (A.seg i).lo (A.seg i).hi)

instance (i) : IsFiniteMeasure (A.weight i) := by
  have : IsFiniteMeasure (volume.restrict (Icc (A.seg i).lo (A.seg i).hi)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  unfold weight
  infer_instance

instance (i) : NullSingletonClass (A.weight i) := by
  constructor
  intro x
  simp [weight]

def μ : Measure Parameter := Measure.sum fun i => (A.weight i).map (A.line i)

instance : IsFiniteMeasure A.μ := by rw [μ, Measure.sum_fintype]; infer_instance

def value (z : Parameter) (v : Point) := coord v z.2 + A.shift z.1 v

theorem matches_iff (z : Parameter) (q : UnitSquare) :
    Selector.matchesProjections (A.value z) q ↔
      ∀ v, A.value z v ∈ Icc (lower q v) (upper q v) := by
  constructor
  · intro h v
    obtain ⟨⟨p, hp, hl⟩, p', hp', hu⟩ := h v
    exact ⟨(Projection.mem hp v).1.trans hl, hu.trans (Projection.mem hp' v).2⟩
  · intro h v
    obtain ⟨p, hp, hl⟩ := (endpoints q v).1.1
    obtain ⟨p', hp', hu⟩ := (endpoints q v).2.1
    exact ⟨⟨p, hp, hl.le.trans (h v).1⟩, p', hp', (h v).2.trans hu.ge⟩

def field : Field where
  μ := A.μ
  finite := measure_ne_top _ _
  value := A.value
  measurable q := by
    simp_rw [matches_iff, ofPred_forall]
    apply IsClosed.measurableSet
    apply isClosed_iInter
    intro v
    have hc : Continuous (fun z => A.value z v) := by
      exact (show Continuous (fun z : Parameter => coord v z.2) by unfold coord; fun_prop).add
        ((continuous_of_discreteTopology (f := fun i => A.shift i v)).comp continuous_fst)
    exact isClosed_Icc.preimage hc

/-- On a tag with zero shift, meeting a marked parameter is exactly
meeting its physical point. The two edge normals suffice for this direction. -/
theorem ordinary_claim {z : Parameter} (h : ∀ v, A.shift z.1 v = 0) (q : UnitSquare) :
    z ∈ A.field.claim q ↔ z.2 ∈ q.closedTile := by
  let c := Real.cos q.angle
  let s := Real.sin q.angle
  have hu : c * c + s * s = 1 := by
    simpa only [c, s, ← sq, add_comm] using Real.sin_sq_add_cos_sq q.angle
  constructor
  · intro hz
    have test (v : Point) (hr : radius q.angle v = 1 / 2) :
        coord v z.2 - coord v q.center ∈ Icc (-(1/2 : ℝ)) (1/2) := by
      have hs := (A.matches_iff z q).mp hz v
      simp only [value, h, add_zero, lower, upper, hr, mem_Icc] at hs
      constructor <;> linarith [hs.1,hs.2]
    have hx := test (c,s) (by
      change (|c*c+s*s| + |c*s-s*c|)/2 = _
      rw [hu, mul_comm c s, sub_self]
      norm_num)
    have hy := test (-s,c) (by
      change (|c*(-s)+s*c| + |c*c-s*(-s)|)/2 = _
      rw [mul_neg, mul_neg, sub_neg_eq_add, hu, mul_comm c s, neg_add_cancel]
      norm_num)
    change (q.coord z.2).1 ∈ Icc _ _ ∧ (q.coord z.2).2 ∈ Icc _ _
    constructor
    · convert hx using 1
      simp only [UnitSquare.coord, coord, s, c]
      ring
    · convert hy using 1
      simp only [UnitSquare.coord, coord, s, c]
      ring
  · intro hz
    apply (A.matches_iff z q).mpr
    intro v
    rw [value, h, add_zero]
    exact Projection.mem hz v

theorem diffuse : A.field.Diffuse := by
  apply Field.diffuse_of_lines A.weight A.line A.embedding rfl
  intro i v
  cases he : (A.seg i).vertical
  · refine ⟨(A.seg i).height * v.2 + A.shift i.val v, .inl fun x => ?_⟩
    simp [field, value, line, he, coord, add_assoc]
  · refine ⟨(A.seg i).height * v.1 + A.shift i.val v, .inr fun x => ?_⟩
    simp [field, value, line, he, coord, add_comm, add_assoc]

def score (a b : Fin A.size → ℝ) : ℝ :=
  ∑ i, ((A.seg i).density : ℝ) * max (b i - a i) 0

theorem mass (S : Set Parameter) :
    A.μ.real S = ∑ i, ((A.seg i).density : ℝ) *
      volume.real (A.line i ⁻¹' S ∩ Icc (A.seg i).lo (A.seg i).hi) := by
  rw [μ, measureReal_def, Measure.sum_apply_of_countable, tsum_fintype,
    ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [(A.embedding i).map_apply]
  change (A.weight i).real _ = _
  rw [weight, measureReal_nnreal_smul_apply, measureReal_def,
    Measure.restrict_apply' measurableSet_Icc]
  rfl

def cost := A.score (fun i => (A.seg i).lo) (fun i => (A.seg i).hi)

theorem total : A.μ.real univ = A.cost := by
  simp [mass, cost, score, Real.volume_real_Icc]

/-- Empty intervals need no evidence, even for rows missed entirely. -/
def Credit (S : Set Parameter) (t : ℝ) : Prop :=
  ∃ a b, t ≤ A.score a b ∧ ∀ i x, x ∈ Ioc (a i) (b i) →
    x ∈ Icc (A.seg i).lo (A.seg i).hi ∧ A.line i x ∈ S

theorem credit {S t} (h : A.Credit S t) : t ≤ A.μ.real S := by
  obtain ⟨a,b,ht,hs⟩ := h
  rw [mass]
  apply ht.trans
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (A.seg i).density.coe_nonneg
  rw [← Real.volume_real_Ioc]
  exact measureReal_mono (fun x hx => (hs i x hx).symm)
    ((measure_mono inter_subset_right).trans_lt isCompact_Icc.measure_lt_top).ne

def Positive (r : Row) : Prop :=
  A.cost ≤ r.cost ∧ ∀ q : UnitSquare, q.closedTile ⊆ rect r.side r.side → Tilted q →
    A.Credit (A.field.claim q) r.target

theorem endpoint {r : Row} (h : A.Positive r) : r.Endpoint :=
  ⟨A.field, A.diffuse, A.total.le.trans h.1, fun q hq ht => A.credit (h.2 q hq ht)⟩

theorem covered {r : Row} (h : A.Positive r) : r.Covered := by
  obtain ⟨_, _, hc⟩ := A.endpoint h
  exact ⟨_, hc⟩

def Ordinary (r : Row) : Prop :=
  A.cost ≤ r.cost ∧ ∀ q : UnitSquare, q.closedTile ⊆ rect r.side r.side →
    A.Credit (Prod.snd ⁻¹' q.closedTile) r.target

private theorem boundary (q : UnitSquare) (ht : Tilted q) :
    A.μ (Prod.snd ⁻¹' (q.closedTile \ q.openTile)) = 0 := by
  let B := { A with shift := fun _ _ => 0 }
  let c := Real.cos q.angle
  let s := Real.sin q.angle
  have hz (v : Point) (hx : v.1 ≠ 0) (hy : v.2 ≠ 0) (a : ℝ) :
      A.μ {z | coord v z.2 - coord v q.center = a} = 0 := by
    apply measure_mono_null _ (B.diffuse v hx hy (a + coord v q.center))
    intro z h
    change coord v z.2 + 0 = _
    rw [add_zero, ← sub_eq_iff_eq_add]
    exact h
  apply measure_mono_null _ (measure_union_null
    (measure_union_null (hz (c,s) ht.2 ht.1 (1/2)) (hz (c,s) ht.2 ht.1 (-(1/2))))
    (measure_union_null (hz (-s,c) (neg_ne_zero.mpr ht.1) ht.2 (1/2))
      (hz (-s,c) (neg_ne_zero.mpr ht.1) ht.2 (-(1/2)))))
  intro z h
  simp only [mem_preimage, mem_sdiff, UnitSquare.closedTile, UnitSquare.openTile,
    mem_prod, mem_Icc, mem_Ioo, UnitSquare.coord] at h
  simp only [mem_union, mem_ofPred_eq, coord, s, c]
  by_contra! hn
  apply h.2
  obtain ⟨⟨⟨hx, hx'⟩, hy, hy'⟩, _⟩ := h
  exact ⟨⟨hx.lt_of_ne (fun h => hn.1.2 (by linear_combination -h)),
          hx'.lt_of_ne (fun h => hn.1.1 (by linear_combination h))⟩,
         hy.lt_of_ne (fun h => hn.2.2 (by linear_combination -h)),
         hy'.lt_of_ne (fun h => hn.2.1 (by linear_combination h))⟩

theorem oneSided {r : Row} (h : A.Ordinary r) : r.OneSided := by
  refine ⟨A.μ.map Prod.snd, measure_ne_top _ _, ?_, ?_, ?_⟩
  · rw [measureReal_def, Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ]
    exact A.total.le.trans h.1
  · intro q ht
    rw [Measure.map_apply measurable_snd (q.isClosed_closedTile.measurableSet.diff
      q.isOpen_openTile.measurableSet)]
    exact A.boundary q ht
  · intro q hq
    rw [measureReal_def, Measure.map_apply measurable_snd q.isClosed_closedTile.measurableSet]
    exact A.credit (h.2 q hq)

end Lines

end SquarePacking.Finite.SevenDeletions
