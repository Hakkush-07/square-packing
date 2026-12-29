module

public import SquarePacking.Deficiency.LocalEstimates.Scale
public import SquarePacking.WastedSpace.SharpWaste.LongLabels
public import SquarePacking.WastedSpace.SharpWaste.Spans.UniformTravel
import Mathlib.Tactic.Linarith

/-! # Localizing flatness by incoming labels

One exceptional set of labels controls the entire board. On a section
restricted to a strip, charge only the exceptional labels near the strip
and the global Jacobian error. This works in both section coordinates.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.LocalEstimates

open SquarePacking.WastedSpace.SharpWaste
open SquarePacking.WastedSpace.SharpWaste.Spans

/-- Section coordinates put the transverse variable first. If J contains
the D-neighborhood of I, only labels in J can be charged for I. -/
structure SectionBound (L D : ℝ) (U : Set ℝ) (S : Set Point) : Prop where
  measurable : MeasurableSet S
  board : S ⊆ rect L L
  local_width : ∀ (t : ℝ) (I J : Set ℝ), MeasurableSet J →
    (∀ x ∈ I, ∀ y, |x - y| ≤ D → y ∈ J) →
    volume {x ∈ I | (x, t) ∈ S} ≤ volume (U ∩ J) + ENNReal.ofReal D

theorem SectionBound.width {L D : ℝ} {U : Set ℝ} {S : Set Point}
    (h : SectionBound L D U S) (t : ℝ) :
    volume {x | (x, t) ∈ S} ≤ volume U + ENNReal.ofReal D := by
  simpa using h.local_width t univ univ MeasurableSet.univ (fun _ _ _ _ => mem_univ _)

private theorem pullback {v : Point → ℝ} {s r L D : ℝ} {U : Set ℝ}
    (F : TransverseFlow v s) (cv : ContDiff ℝ 1 v) (mu : MeasurableSet U)
    (hs : s ≤ 0) (hr : L ≤ r)
    (travel : ∀ t y, |F.position t y - y| ≤ D)
    (image : ∀ {G : Set ℝ}, MeasurableSet G → ∀ {t : ℝ}, t ∈ Icc s r →
      volume (F.position t '' G) ≤ volume G + ENNReal.ofReal D) :
    SectionBound L D U (rect L L ∩ F.label ⁻¹' U) := by
  have cl : Continuous F.label := continuous_iff_continuousAt.mpr
    fun p => (F.hasFDerivAt_label cv p).continuousAt
  refine ⟨(measurableSet_Icc.prod measurableSet_Icc).inter (cl.measurable mu),
    inter_subset_left, ?_⟩
  intro t I J mj inside
  by_cases time : t ∈ Icc s r
  · apply le_trans (measure_mono ?_) (image (mu.inter mj) time)
    rintro x ⟨hx, _, out⟩
    have m := travel t (F.label (x, t))
    rw [F.position_label (x, t)] at m
    exact ⟨F.label (x, t), ⟨out, inside x hx _ m⟩, F.position_label (x, t)⟩
  · have empty : {x ∈ I | (x, t) ∈ rect L L ∩ F.label ⁻¹' U} = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun _ h => time (Icc_subset_Icc hs hr h.2.1.2)
    rw [empty, measure_empty]
    exact bot_le

private theorem guards {L S D : ℝ} (ps : 0 < S) (nd : 0 ≤ D) :
    ∃ G : Set ℝ, MeasurableSet G ∧ volume G ≤ ENNReal.ofReal (2 * (S + D)) ∧
      ∀ x ∈ Icc 0 L, ∀ y, |x - y| ≤ D → y ∉ G → Icc (y - S) (y + S) ⊆ Icc 0 L := by
  refine ⟨Icc (-D) S ∪ Icc (L - S) (L + D), measurableSet_Icc.union measurableSet_Icc, ?_, ?_⟩
  · apply (measure_union_le ..).trans_eq
    rw [Real.volume_Icc, Real.volume_Icc, sub_neg_eq_add,
      show L + D - (L - S) = S + D by ring, ← ENNReal.ofReal_add (by positivity) (by positivity),
      two_mul]
  intro x hx y h out
  obtain ⟨lo, hi⟩ := abs_le.mp h
  apply Icc_subset_Icc
  · by_contra! low
    exact out (Or.inl ⟨by linarith [hx.1], by linarith⟩)
  · by_contra! high
    exact out (Or.inr ⟨by linarith, by linarith [hx.2]⟩)

/-- For each direction one set of bad labels of width O(E / e) suffices.
Within any strip, the overhead in addition to the nearby bad labels is
only O(E). The estimate holds at every height, including the endpoints. -/
theorem flat_sections {M α : ℝ} (pm : 0 < M) (pa : 0 < α) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {E e δ : ℝ}, P.waste ≤ E → 0 < e → e ≤ 1 → 1 ≤ E * e →
      e ≤ δ / 2 → δ ≤ slopeCutoffAngle → ∀ d : TransportDirection,
      ∃ (U : Set ℝ) (S : Set Point), MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (A * E / e) ∧
        SectionBound L (B * E) U S ∧ ∀ z ∈ rect L L, z ∉ S →
          phaseFlat P.pinwheelCompletion d M (e ^ 2) α (d.physical z) := by
  obtain ⟨A, C, ha, hc, labels⟩ := regular_labels
  obtain ⟨J, pj, cost⟩ := label_budget
  obtain ⟨K, pk, travel⟩ := uniform_travel
  obtain ⟨_, _, flow⟩ := packing_flow
  obtain ⟨c, ⟨pc, sc⟩, scale⟩ := flat_scale pm pa hc
  let B := K + J
  have pb : 0 < B := add_pos pk pj
  refine ⟨A / c + 2 * (20 * M + 1) * A / c ^ 2 + 2 * (20 * M + 1 + B), B,
    by positivity, pb, ?_⟩
  intro n L P hl E e δ he pe se large cut hs d
  have nw := P.waste_nonneg hl hl
  have ne := nw.trans he
  have hp : 0 < δ := by linarith
  have cap : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  let R := 10 * M / e ^ 2
  let T := (20 * M + 1) / e ^ 2
  have pr : 0 < R := by unfold R; positivity
  have pt : 0 < T := by unfold T; positivity
  let s : ℝ := (⌊-R - 1⌋ : ℤ)
  have start : s ≤ -R - 1 := Int.floor_le _
  have before : s ≤ -1 := by linarith
  have entry : gridPhase s = 1 := gridPhase_intCast _
  have stop : 0 ≤ L + R := by positivity
  obtain ⟨cv, _, flows⟩ := flow _ (P.pinwheelCompletion_disjoint hl hl) hp cap d
  obtain ⟨F⟩ := flows s
  obtain ⟨room, error⟩ := scale pe se
  obtain ⟨V, mv, width, _, good⟩ := labels P hl hp hs d F before entry stop pt pr
    (show 0 < c ^ 2 / e by positivity) (show 0 < c * e by positivity)
    ((mul_le_of_le_one_left pe.le sc).trans cut) room
  obtain ⟨G, mg, bound, inside⟩ := guards (L := L) pt (mul_nonneg pb.le ne)
  have move (t y) : |F.position t y - y| ≤ B * E :=
    (travel P hl hp cap F t y).trans (mul_le_mul (by unfold B; linarith) he nw pb.le)
  refine ⟨V ∪ G, rect L L ∩ F.label ⁻¹' (V ∪ G), mv.union mg, ?_, ?_, ?_⟩
  · apply (measure_union_le ..).trans
    apply (add_le_add width bound).trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (label_width ha pb pm pc pe se large he)
  · apply pullback F cv (mv.union mg) (by linarith : s ≤ 0) (le_add_of_nonneg_right pr.le) move
    obtain ⟨D, budget, mass⟩ := cost P hl hp hs d F before stop
    intro I mi t ht
    exact (budget.image cv mi ht).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
      (mass.trans (mul_le_mul (by unfold B; linarith) he nw pb.le))))
  rintro ⟨x, t⟩ hz out
  let y := F.label (x, t)
  have eq : F.position t y = x := F.position_label (x, t)
  have near := move t y
  rw [eq] at near
  have safe : y ∉ V ∪ G := fun h => out ⟨hz, h⟩
  have times : Icc (t - R) (t + R) ⊆ Icc s (L + R) :=
    Icc_subset_Icc (by linarith [show 0 ≤ t from hz.2.1]) (add_le_add hz.2.2 le_rfl)
  obtain ⟨b, fit⟩ := (good y (fun h => safe (Or.inl h))).2 t times
    (inside x hz.1 y near (fun h => safe (Or.inr h))) x (Or.inl eq.symm)
  refine ⟨b, ?_⟩
  rw [phase_box]
  exact (mul_le_mul_of_nonneg_left fit (sq_nonneg _)).trans error

end SquarePacking.Deficiency.LocalEstimates
