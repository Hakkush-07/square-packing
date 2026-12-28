module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FixedLabels
public import SquarePacking.WastedSpace.SharpWaste.Gap.WidthCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # High material carried by a single exceptional set of crossing labels
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {μ d q ε : ℝ}

def seams (P : Packing (Fin n) L L) :=
  rect L L \ ⋃ i, (P.tile i).openTile

theorem seams_size (P : Packing (Fin n) L L) (hl : 0 ≤ L) :
    MeasurableSet (seams P) ∧ volume (seams P) = ENNReal.ofReal P.waste := by
  have m := fun i => (P.tile i).isOpen_openTile.measurableSet
  have eq : volume (⋃ i, (P.tile i).openTile) = Fintype.card (Fin n) := by
    rw [measure_iUnion P.disjoint m]
    simp [tsum_fintype]
  refine ⟨(measurableSet_Icc.prod measurableSet_Icc).diff (MeasurableSet.iUnion m),?_⟩
  have sub := iUnion_subset fun i =>
    (P.tile i).openTile_subset_closedTile.trans (P.contained i)
  rw [seams,measure_sdiff sub (MeasurableSet.iUnion m).nullMeasurableSet
    (by simp [eq]),eq,Packing.volume_rect hl]
  simp [Packing.waste,ENNReal.ofReal_sub]

theorem in_board (j : TransportDirection) {z : Point} :
    j.physical z ∈ rect L L ↔ z ∈ rect L L := by
  cases j <;> simp [rect,TransportDirection.physical,and_comm]

/-- Off the common exceptional area the high bit on a retained leaf
can only come from one fixed set of opposite entering labels. -/
def OnMaterial (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) (p b μ : ℝ) (T : Set ℝ) (z : Point) :=
  Agreement f R j p b μ z (raw P.tile ((axis j).physical z)) ∧
    (high P (axis j) p z = 1 → (f (!j)).flow.label z.swap ∈ T)

theorem fixed_material :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {μ d q ε : ℝ},
    0 ≤ L → 0 < δ → δ ≤ slopeCutoffAngle → s ≤ -5 → L + 5 ≤ r → 0 ≤ ε →
    Leaves f R μ d q ε → ∀ j,
    ∃ T : Set ℝ, FixedLabels (f j).flow (f (!j)).flow L (ε * x ^ 24 + C * P.waste) T ∧
    ∃ X : Set Point, MeasurableSet X ∧
      volume X ≤ ENNReal.ofReal (2 * ε * x ^ 36 + P.waste) ∧
    ∀ y ∈ Icc 0 L, ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (ε * x ^ 24) ∧
    ∀ u ∈ Icc 0 L, u ∉ U → ∀ z ∈ rect L L,
      z.1 = move (f j).flow y z.2 u → z ∉ X →
      OnMaterial f R j (d * (1 / x ^ 6)) (q * (1 / x ^ 6)) μ T z := by
  obtain ⟨V,pv,travel⟩ := uniform_travel
  obtain ⟨B,pb,budget⟩ := label_budget
  obtain ⟨_,_,flow⟩ := packing_flow
  refine ⟨4 * V + 2 * B,by positivity,?_⟩
  intro n L x s r δ M α N k K J A ρ ξ D h γ Z P f R μ d q ε hl hp cap start stop ne both j
  obtain ⟨X,mx,cx,get⟩ := both j
  obtain ⟨Y,my,cy,other⟩ := both (!j)
  obtain ⟨U,mu,cu,agree⟩ := other 0 (left_mem_Icc.mpr hl)
  have hs : δ ≤ π / 8 := by unfold slopeCutoffAngle at cap; linarith [pi_pos]
  have hw := (flow _ (P.pinwheelCompletion_disjoint hl hl) hp hs (axis (!j))).1
  have perp (z : Point) : (axis (!j)).sectionVelocity (capVelocity P.pinwheelCompletion δ)
      z.swap = -(axis j).sectionVelocity (capVelocity P.pinwheelCompletion δ) z := by
    cases j <;> simp [axis,TransportDirection.sectionVelocity]
  obtain ⟨cost,g,small⟩ := budget P hl hp cap (axis (!j)) (r := r) (f (!j)).flow
    (by linarith) (by linarith)
  obtain ⟨T,ok,back⟩ := fixed_labels (F := (f j).flow) g hw perp hl
    (Icc_subset_Icc (by linarith) (by linarith)) small (travel P hl hp hs _) mu cu (by positivity)
  have swap : MeasurePreserving Prod.swap (volume : Measure Point) volume :=
    Measure.measurePreserving_swap
  obtain ⟨ms,cs⟩ := seams_size P hl
  let V' := (axis j).physical ⁻¹' seams P
  have mv : MeasurableSet V' := (axis j).physical.continuous.measurable ms
  refine ⟨T,?_,X ∪ Prod.swap ⁻¹' Y ∪ V', (mx.union (measurable_swap my)).union mv,?_,?_⟩
  · convert ok using 1
    ring
  · have cv : volume V' = ENNReal.ofReal P.waste :=
      ((axis j).volume_preimage_physical _).trans cs
    apply (measure_union_le ..).trans
    apply (add_le_add ((measure_union_le ..).trans
      (add_le_add cx ((swap.measure_preimage my.nullMeasurableSet).trans_le cy))) cv.le).trans
    have nw := P.waste_nonneg hl hl
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) nw]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  intro y hy
  obtain ⟨S,m,c,good⟩ := get _ hy
  refine ⟨S,m,c,?_⟩
  intro u hu clean z hz pos outside
  have hit : (axis j).physical z ∈ ⋃ i, (P.tile i).openTile := by
    by_contra miss
    exact outside (.inr ⟨(in_board _).mpr hz,miss⟩)
  obtain ⟨i,hi⟩ := mem_iUnion.mp hit
  have tile : (axis j).physical z ∈ (P.pinwheelCompletion (.inl i)).closedTile :=
    (P.tile i).openTile_subset_closedTile hi
  have read := good _ hu clean z hz pos (fun h => outside (.inl (.inl h))) (.inl i) tile
  have rawEq : raw P.tile ((axis j).physical z) = (P.pinwheelCompletion (.inl i)).inclination :=
    tileField_of_mem P.tile P.disjoint _ hi
  refine ⟨by rw [rawEq]; exact read,?_⟩
  intro bit
  by_contra normal
  obtain ⟨a,ha,out,eq⟩ := back z.swap ⟨hz.2,hz.1⟩ normal
  have conv : (axis (!j)).physical z.swap = (axis j).physical z := by cases j <;> rfl
  have flip := agree a ha out z.swap ⟨hz.2,hz.1⟩ eq (fun h => outside (.inl (.inr h)))
    (.inl i) (conv.symm ▸ tile)
  rw [high,highBit,rawEq] at bit
  split at bit
  next e =>
    rw [e] at read flip
    exact read.no_crossing flip
  exact zero_ne_one bit

end SquarePacking.WastedSpace.SharpWaste.Gap
