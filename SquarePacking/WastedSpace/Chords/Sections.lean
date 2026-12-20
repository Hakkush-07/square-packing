module

public import SquarePacking.WastedSpace.FixedOrientations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Chords in the direction of a tile

Parameterize each chord by the original horizontal coordinate. In a row
of parallel tiles all the resulting intervals have width cos θ. Their
uncovered length controls both the row count and the positions of the
centres, even if intervals touch at their endpoints.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Chords

def shear (t : ℝ) (p : Point) : Point := (p.1, t * p.1 + p.2)

theorem continuous_shear (t : ℝ) : Continuous (shear t) := by unfold shear; fun_prop

theorem shear_injective (t : ℝ) : Function.Injective (shear t) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simp only [shear, Prod.mk.injEq] at h ⊢
  exact ⟨h.1, by rw [h.1] at h; exact add_left_cancel h.2⟩

theorem shear_preserving (t : ℝ) : MeasurePreserving (shear t) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun x y => t*x + y) (by unfold Function.uncurry; fun_prop)
    (Filter.Eventually.of_forall fun x => (measurePreserving_add_left volume (t*x)).map_eq)

def cut (U : Set Point) (t y : ℝ) : Set ℝ := (fun x => shear t (x, y)) ⁻¹' U

theorem cut_measurable {U : Set Point} (h : MeasurableSet U) (t y : ℝ) :
    MeasurableSet (cut U t y) :=
  h.preimage ((continuous_shear t).measurable.comp (measurable_id.prodMk measurable_const))

def holes {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) : Set Point :=
  rect L L \ ⋃ i, (P.tile i).openTile

def gap {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (t y : ℝ) : ℝ :=
  volume.real (cut (holes P) t y)

def aligned (q : UnitSquare) (θ : ℝ) : Prop := orientation q.angle = orientation θ

theorem aligned_open {q : UnitSquare} {θ : ℝ} (h : aligned q θ) :
    q.openTile = (UnitSquare.mk q.center θ).openTile := by
  rw [← q.openTile_canonical, ← (UnitSquare.mk q.center θ).openTile_canonical]
  simp [UnitSquare.canonical, UnitSquare.signedAngle, show orientation q.angle = _ from h]

/-- On a nonempty section of a parallel tile, the transverse coordinate
is constant and the horizontal coordinate advances by cos θ per unit. -/
theorem cut_interval {q : UnitSquare} {θ : ℝ} (h : aligned q θ)
    (hc : 0 < Real.cos θ) {y : ℝ} (hit : (cut q.openTile (Real.tan θ) y).Nonempty) :
    ∃ a : ℝ, cut q.openTile (Real.tan θ) y = Ioo a (a + Real.cos θ) ∧
      |q.center.1 - (a + Real.cos θ / 2)| ≤ |Real.sin θ| / 2 := by
  let Q : UnitSquare := ⟨q.center, θ⟩
  obtain ⟨x,hx⟩ := hit
  let p (u : ℝ) := shear (Real.tan θ) (u,y)
  have hp : p x ∈ Q.openTile := (aligned_open h) ▸ (show p x ∈ q.openTile from hx)
  let v := (Q.coord (p x)).2
  have hv : v ∈ Ioo (-(1 / 2)) (1 / 2) := hp.2
  have same (u : ℝ) : (Q.coord (p u)).2 = v := by
    unfold v p Q
    simp only [UnitSquare.coord,shear, Real.tan_eq_sin_div_cos]
    field_simp
    ring
  let a := q.center.1 - v * Real.sin θ - Real.cos θ / 2
  refine ⟨a,?_,?_⟩
  · rw [aligned_open h]
    ext u
    change p u ∈ Q.openTile ↔ _
    have he := congrArg Prod.fst (Q.verticalLine_coord (p u))
    rw [show (Q.coord (p u)).2 = v from same u] at he
    change q.center.1 + (Q.coord (p u)).1 * Real.cos θ - v * Real.sin θ = u at he
    change ((Q.coord (p u)).1 ∈ Ioo _ _ ∧ (Q.coord (p u)).2 ∈ Ioo _ _) ↔ _
    rw [same u, and_iff_left hv]
    simp only [a, mem_Ioo]
    constructor
    · rintro ⟨lo,hi⟩
      constructor <;> linarith [mul_lt_mul_of_pos_right lo hc, mul_lt_mul_of_pos_right hi hc]
    · rintro ⟨lo,hi⟩
      constructor <;> apply lt_of_mul_lt_mul_right _ hc.le <;> linarith
  · rw [show q.center.1 - (a + Real.cos θ / 2) = v * Real.sin θ by unfold a; ring, abs_mul]
    linarith [mul_le_mul_of_nonneg_right (abs_lt.mpr hv).le (abs_nonneg (Real.sin θ))]


variable {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L)

/-- Counting the intervals on a crossing chord also controls the integer
offset of every tile it meets. No distinction between overlap of boundaries
and exact contact is needed for these open intervals. -/
theorem count_row {θ y : ℝ} (hc : 0 < Real.cos θ) (hL : 0 ≤ L)
    (cross : ∀ x ∈ Icc 0 L, shear (Real.tan θ) (x, y) ∈ rect L L)
    (parallel : ∀ i, (cut (P.tile i).openTile (Real.tan θ) y).Nonempty → aligned (P.tile i) θ) :
    (∃ m : ℕ, L = m * Real.cos θ + gap P (Real.tan θ) y) ∧
    ∀ i, (cut (P.tile i).openTile (Real.tan θ) y).Nonempty →
      ∃ j : ℕ, |(P.tile i).center.1 - (j + 1 / 2) * Real.cos θ| ≤
        gap P (Real.tan θ) y + |Real.sin θ| / 2 := by
  classical
  let c := Real.cos θ
  let I (i : Fin n) := cut (P.tile i).openTile (Real.tan θ) y
  let s := Finset.univ.filter fun i => (I i).Nonempty
  have mem (i) : i ∈ s ↔ (I i).Nonempty := by simp [s]
  have ex (i) : ∃ a : ℝ, i ∈ s →
      I i = Ioo a (a + c) ∧ |(P.tile i).center.1 - (a + c / 2)| ≤ |Real.sin θ| / 2 := by
    by_cases hi : i ∈ s
    · have hit := (mem i).mp hi
      obtain ⟨a,ha⟩ := cut_interval (parallel i hit) hc hit
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose a ha using ex
  have inc (i) : I i ⊆ Ioo 0 L := fun _ hx => (P.openTile_subset i hx).1
  have dis : Pairwise fun i j => Disjoint (I i) (I j) :=
    fun _ _ h => (P.disjoint h).preimage _
  have mass (s' : Finset (Fin n)) (sub : s' ⊆ s) :
      volume.real (⋃ i ∈ s', I i) = s'.card * c := by
    rw [measureReal_biUnion_finset (fun _ _ _ _ h => dis h)
      (fun i _ => cut_measurable (P.tile i).isOpen_openTile.measurableSet _ _)
      (fun i _ => (measure_mono (inc i)).trans_lt measure_Ioo_lt_top |>.ne)]
    have hi (i) (h : i ∈ s') : volume.real (I i) = c := by
      rw [(ha i (sub h)).1, Real.volume_real_Ioo, add_sub_cancel_left, max_eq_left hc.le]
    rw [Finset.sum_congr rfl hi]
    simp
  have eq : cut (holes P) (Real.tan θ) y = Icc 0 L \ ⋃ i ∈ s, I i := by
    ext x
    simp only [cut, holes, mem_preimage, mem_sdiff, mem_iUnion]
    constructor
    · rintro ⟨h,g⟩
      exact ⟨h.1, fun ⟨i,_,hi⟩ => g ⟨i,hi⟩⟩
    · rintro ⟨h,g⟩
      exact ⟨cross x h, fun ⟨i,hi⟩ => g ⟨i, (mem i).mpr ⟨x, hi⟩, hi⟩⟩
  have loss : gap P (Real.tan θ) y = L - s.card * c := by
    unfold gap
    rw [eq, measureReal_sdiff (iUnion₂_subset fun i _ => (inc i).trans Ioo_subset_Icc_self)
      (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
        cut_measurable (P.tile i).isOpen_openTile.measurableSet _ _) measure_Icc_lt_top.ne,
      mass s (Finset.Subset.refl _),Real.volume_real_Icc,sub_zero,max_eq_left hL]
  refine ⟨⟨s.card, by rw [loss]; unfold c; ring⟩, ?_⟩
  intro i hit
  have hi := (mem i).mpr hit
  have bd (j) (hj : j ∈ s) : 0 ≤ a j ∧ a j + c ≤ L :=
    (Ioo_subset_Ioo_iff (lt_add_of_pos_right _ hc)).mp ((ha j hj).1 ▸ inc j)
  let pred (j) := a j < a i
  have left : (s.filter pred).card * c ≤ a i := by
    rw [← mass _ (Finset.filter_subset _ _)]
    suffices (⋃ j ∈ s.filter pred, I j) ⊆ Ioo 0 (a i) by
      simpa [Real.volume_real_Ioo, max_eq_left (bd i hi).1] using
        measureReal_mono (μ := volume) this measure_Ioo_lt_top.ne
    refine iUnion₂_subset fun j hj => ?_
    obtain ⟨js,lt⟩ := Finset.mem_filter.mp hj
    change a j < a i at lt
    have sep : Disjoint (I j) (I i) := dis (show j ≠ i by rintro rfl; exact lt.false)
    rw [(ha j js).1, (ha i hi).1,Ioo_disjoint_Ioo,max_eq_right lt.le,
      min_eq_left (add_le_add_left lt.le _)] at sep
    rw [(ha j js).1]
    exact Ioo_subset_Ioo (bd j js).1 sep
  have right : (s.filter fun j => ¬ pred j).card * c ≤ L - a i := by
    rw [← mass _ (Finset.filter_subset _ _)]
    suffices (⋃ j ∈ s.filter fun j => ¬ pred j, I j) ⊆ Ioo (a i) L by
      have h : 0 ≤ L - a i := by linarith [(bd i hi).2,show 0 < c from hc]
      simpa [Real.volume_real_Ioo,max_eq_left h] using
        measureReal_mono (μ := volume) this measure_Ioo_lt_top.ne
    refine iUnion₂_subset fun j hj => ?_
    obtain ⟨js,ge⟩ := Finset.mem_filter.mp hj
    rw [(ha j js).1]
    exact Ioo_subset_Ioo (le_of_not_gt ge) (bd j js).2
  have card := congrArg (fun n : ℕ => (n : ℝ) * c)
    (Finset.card_filter_add_card_filter_not (s := s) pred)
  simp only [Nat.cast_add] at card
  refine ⟨(s.filter pred).card, ?_⟩
  rw [loss]
  change |(P.tile i).center.1 - (_ + _) * c| ≤ _
  have e := abs_le.mp (ha i hi).2
  apply abs_le.mpr
  constructor <;> linarith only [left,right,card,e.1,e.2]

end SquarePacking.WastedSpace.Chords
