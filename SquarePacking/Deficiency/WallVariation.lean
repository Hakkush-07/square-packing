module

public import SquarePacking.Deficiency.WallVariation.Omissions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common retained set on a local wall interval

The starting exclusions, the two peak cutoffs and the variation
estimate all refer to the same ordered pair. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallVariation

open WastedSpace.SharpWaste

open Spans WallPhase

/-- Allow for both the displacement of a moving center and the
spacing of a shifted pair. The constant is independent of the grid. -/
theorem enlargement :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L δ E p : ℝ} (P : Packing (Fin n) L L),
    0 ≤ L → 0 < δ → δ ≤ Real.pi / 8 → P.waste ≤ E → p ≤ E →
    ∀ {dir : TransportDirection} {l : ℝ}
      (F : TransverseFlow (dir.sectionVelocity (capVelocity P.pinwheelCompletion δ)) l)
      (y z x : ℝ) {a h : ℝ}, |a - z| ≤ p → |h| ≤ p →
    rowSpan (move F y x a) (2 * |h|) ⊆ rowSpan z (C * E) ∧
      F.label (a,y) ∈ rowSpan z (C * E) := by
  obtain ⟨C,pc,travel⟩ := uniform_travel
  refine ⟨2 * C + 3, by positivity, ?_⟩
  intro n L δ E p P hl hp hs waste pe dir l F y z x a h ha hh
  let b := F.label (a,y)
  have step (s) := (travel P hl hp hs F s b).trans (mul_le_mul_of_nonneg_left waste pc.le)
  have anchor := step y
  rw [show F.position y b = a from F.position_label (a,y)] at anchor
  have ne := (P.waste_nonneg hl hl).trans waste
  have ns := mul_nonneg pc.le ne
  have h1 := abs_le.mp anchor
  have h2 := abs_le.mp (step x)
  have h3 := abs_le.mp ha
  change Icc (F.position x b - _) (F.position x b + _) ⊆ _ ∧ b ∈ _
  refine ⟨Icc_subset_Icc ?_ ?_, ?_, ?_⟩ <;> linarith

/-- For all shifts between the distortion scale and the phase scale
the cost of the two peak exclusions is at most twelve times the
local mass divided by the tilt cutoff. -/
theorem retained {n : ℕ} {L δ d k σ η y t q l r u h H A : ℝ}
    {P : Packing (Fin n) L L} {dir : TransportDirection}
    {F : TransverseFlow (dir.sectionVelocity (capVelocity P.pinwheelCompletion δ)) l}
    {D : ℝ → ℝ} {w : Point → ℝ≥0∞} {I J M R X : Set ℝ}
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (first : Endpoint P.pinwheelCompletion dir δ d L k σ η y q M R)
    (budget : EntryBudget P.pinwheelCompletion δ dir F r D)
    (hy : y ∈ Icc l r) (ht : t ∈ Icc l r) (pu : 0 < u) (su : u ≤ 1 / 2)
    (pd : 0 < d) (near : |h| ≤ 1 / d) (large : 2 * (1 / d * u) ≤ |h|)
    (ph : 0 < H) (nk : 0 ≤ k * d) (low : k * d ≤ H / 2)
    (mx : MeasurableSet X)
    (safe : ∀ z ∈ Icc 0 L \ X, Safe F D y (1 / d) u (1 / d * u) z)
    (mi : MeasurableSet I) (mj : MeasurableSet J)
    (inside : ∀ z ∈ I, z ∈ Icc 0 L ∧ z + h ∈ Icc 0 L)
    (room : ∀ z ∈ I, ∀ x ∈ Icc y t, ∀ a, |a - z| ≤ 1 / d →
      rowSpan (move F y x a) (2 * |h|) ⊆ J)
    (mw : Measurable w) (cost : (∫⁻ a in Icc y t ×ˢ J, w a) ≤ ENNReal.ofReal A) :
    let g := magnitude P.pinwheelCompletion δ (across dir)
    let U := g ∘ flight F y id
    let V := g ∘ flight F y (fun z => z + h)
    Along g w → Controlled (g ∘ Prod.swap) (w ∘ Prod.swap) →
    ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ I ∧
      volume (I \ S) ≤ 2 * (volume X + ENNReal.ofReal (6 * A / H)) ∧
      (∀ z ∈ S, z ∈ Icc 0 L \ X ∧ z + h ∈ Icc 0 L \ X) ∧
      (∀ z ∈ S, ∀ x ∈ Icc y t, U (x,z) ∈ Icc 0 H ∧ V (x,z) ∈ Icc 0 H) ∧
      pairMass (Icc y t) S U V Spans.difference ≤ ENNReal.ofReal (12 * |h|) *
        ENNReal.ofReal A := by
  intro g U V along lines
  obtain ⟨_,_,flow⟩ := packing_flow
  have hd := P.pinwheelCompletion_disjoint hl hl
  have hv := (flow _ hd hp hs dir).1
  let G := (I ∪ ((fun z : ℝ => z - h) ⁻¹' I)) \ X
  have mg : MeasurableSet G := (mi.union ((measurable_id'.sub_const h) mi)).diff mx
  have board (a) (ha : a ∈ G) : a ∈ Icc 0 L \ X := by
    refine ⟨?_,ha.2⟩
    rcases ha.1 with ha|ha
    · exact (inside a ha).1
    simpa using (inside (a-h) ha).2
  have zero (a : ℝ) : |a - a| ≤ 1 / d := by rw [sub_self,abs_zero]; positivity
  have keep (a) (ha : a ∈ G) (x) (hx : x ∈ Icc y t) : move F y x a ∈ J := by
    suffices rowSpan (move F y x a) (2 * |h|) ⊆ J from
      this ⟨sub_le_self _ (by positivity),le_add_of_nonneg_right (by positivity)⟩
    rcases ha.1 with ha|ha
    · exact room _ ha x hx a (zero a)
    exact room (a-h) ha x hx a (by simpa using near)
  obtain ⟨Z,mz,small,good⟩ := omit_high budget hv (section_speed hd hp hs dir)
    hy ht pu su mg (fun z hz => safe _ (board z hz)) mj keep mw along ph
    (fun z _ => (first.bound hl hp hs nk z).trans low) cost
  obtain ⟨S,ms,sub,loss,out⟩ := remove_both mi (mx.union mz) h
  have both (z) (hz : z ∈ S) : z ∈ G ∧ z+h ∈ G :=
    ⟨⟨.inl (sub hz),fun m => (out z hz).1 (.inl m)⟩,
      ⟨.inr (show z+h-h ∈ I by simpa using sub hz),fun m => (out z hz).2 (.inl m)⟩⟩
  refine ⟨S,ms,sub,loss.trans ?_,fun z hz =>
    ⟨board _ (both z hz).1,board _ (both z hz).2⟩,?_,?_⟩
  · have le := (measure_union_le X Z (μ := volume)).trans (add_le_add le_rfl small)
    gcongr
  · intro z hz x hx
    exact ⟨⟨norm_nonneg _,good z (both z hz).1 (fun m => (out z hz).1 (.inr m)) x hx⟩,
      ⟨norm_nonneg _,good (z+h) (both z hz).2 (fun m => (out z hz).2 (.inr m)) x hx⟩⟩
  exact (pair_variation budget hv hy pu su measurableSet_Icc (Icc_subset_Icc hy.1 ht.2)
    ms (fun z hz => safe _ (board _ (both z hz).1)) (by positivity) near large mj
    (fun z hz x hx => room z (sub hz) x hx z (zero z)) mw lines).trans (by gcongr)

end SquarePacking.Deficiency.WallVariation
