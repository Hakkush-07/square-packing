module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FixedMaterial
public import SquarePacking.WastedSpace.SharpWaste.ThreeAngles.RawError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Local constancy of the high tile indicator away from waste -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans Charging ThreeAngles Real Typical

variable {n : ℕ} {L δ p t : ℝ} {P : Packing (Fin n) L L}

/-- Extend the indicator beyond the walls to compare a path which can
leave the board and come back. Only its values on the board are used. -/
structure CleanBits (P : Packing (Fin n) L L) (d : TransportDirection) (p : ℝ)
    (Q : Set Point) (bit : Point → ℝ) : Prop where
  measurable : MeasurableSet Q
  agree : ∀ z ∉ Q, z ∈ rect L L → bit z = high P d p z
  same : ∀ z ∉ Q, ∀ u ∉ Q, dist u z ≤ 1 → bit u = bit z

private theorem nearby_disk {u z : Point} (near : dist u z ≤ 1) : u ∈ disk z 4 := by
  let e := Complex.equivRealProdCLM.symm
  change dist (e u) (e z) < 4
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  change |u.1 - z.1| + |u.2 - z.2| < 4
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at near
  linarith [near.1,near.2]

def bitCost (C p E : ℝ) := 2 * E + (diskArea 10).toReal * E / (p / (4 * C))

theorem bit_exceptions (P : Packing (Fin n) L L) (hl : 0 ≤ L)
    {C : ℝ} (pc : 0 < C) (pp : 0 < p) :
    ∃ Q : Set Point, MeasurableSet Q ∧ volume Q ≤ ENNReal.ofReal (bitCost C p P.waste) ∧
      ∀ z ∉ Q, z ∉ seams P ∧ (∃ i, z ∈ (P.pinwheelCompletion i).closedTile) ∧
        C * wasteAt P.pinwheelCompletion z < p / 4 := by
  let U := (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ
  let A := toMeasurable volume U
  let B := {z | p / (4 * C) ≤ wasteAt P.pinwheelCompletion z}
  have hw : volume U = ENNReal.ofReal P.waste := P.volume_pinwheelCompletion_uncovered hl
  have mw := P.waste_nonneg hl hl
  obtain ⟨it,wt⟩ := integral_wasteAt _ (hw.trans_ne ENNReal.ofReal_ne_top)
  have tail := tail_volume it (wasteAt_nonneg _) (by positivity : 0 < p / (4 * C))
  rw [wt,hw,ENNReal.toReal_ofReal mw] at tail
  obtain ⟨ms,cs⟩ := seams_size P hl
  have ma : MeasurableSet A := measurableSet_toMeasurable _ _
  have mb : MeasurableSet B := measurableSet_le measurable_const (measurable_wasteAt _)
  refine ⟨seams P ∪ A ∪ B,(ms.union ma).union mb,?_,?_⟩
  · have ca : volume A = ENNReal.ofReal P.waste := (measure_toMeasurable U).trans hw
    apply (measure_union_le ..).trans
    apply (add_le_add ((measure_union_le ..).trans (add_le_add cs.le ca.le)) tail).trans
    rw [← ENNReal.ofReal_add mw mw,← ENNReal.ofReal_add (by positivity) (by positivity),
      ← two_mul]
    exact le_rfl
  intro z out
  refine ⟨fun h => out (.inl (.inl h)),mem_iUnion.mp (by
    by_contra miss
    exact out (.inl (.inr (subset_toMeasurable volume U miss)))),?_⟩
  have small : wasteAt P.pinwheelCompletion z < p / (4 * C) :=
    lt_of_not_ge (fun h => out (.inr h))
  linarith [(lt_div_iff₀ (by positivity)).mp small]

/-- On the complement of a region of area O(waste / p), two
readings at distance at most one must agree. -/
theorem clean_bits :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L δ p t : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
    0 < δ → δ ≤ π / 8 → 0 < p → 2 * t ≤ p → SingleHigh P.pinwheelCompletion δ t p →
    ∀ d : TransportDirection, ∃ Q bit, CleanBits P d p Q bit ∧
      volume Q ≤ ENNReal.ofReal (bitCost C p P.waste) := by
  obtain ⟨C,pc,control⟩ := exists_near_capField_error
  refine ⟨C,pc,?_⟩
  intro n L δ p t P hl hp hs pp sep single d
  obtain ⟨U,mu,cu,ok⟩ := bit_exceptions P hl pc pp
  let field := capField P.pinwheelCompletion δ
  let bit : Point → ℝ := fun z => if 3 * p / 4 < ‖field z‖ then 1 else 0
  have read (z) (hz : z ∉ U) (i) (hit : (disk z 4 ∩
      (P.pinwheelCompletion i).closedTile).Nonempty) :
      bit z = highBit p (P.pinwheelCompletion i).inclination := by
    have err := (abs_norm_sub_norm_le _ _).trans_lt
      ((control _ (P.pinwheelCompletion_disjoint hl hl) hp hs i z hit).trans_lt (ok z hz).2.2)
    have typ := single.2.2 i
    have up := (typ.elim (fun h => h.trans single.2.1) Eq.le).trans single.1
    rw [norm_capVector hp hs,min_eq_left up,abs_lt] at err
    unfold bit field highBit
    rcases typ with low|eq
    · rw [ite_eq_right (by linarith [err.2]),ite_eq_right (by linarith)]
    rw [ite_eq_left (by linarith [err.1]),ite_eq_left eq]
  have refl (z : Point) : z ∈ disk z 4 := nearby_disk (by simp)
  refine ⟨d.physical ⁻¹' U,bit ∘ d.physical,⟨d.physical.continuous.measurable mu,?_,?_⟩,
    (d.volume_preimage_physical U).trans_le cu⟩
  · intro z hz hm
    have occ : d.physical z ∈ ⋃ i, (P.tile i).openTile := by
      by_contra miss
      exact (ok _ hz).1 ⟨(in_board d).mpr hm,miss⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp occ
    have rawEq : raw P.tile (d.physical z) = (P.pinwheelCompletion (.inl i)).inclination :=
      tileField_of_mem P.tile P.disjoint _ hi
    rw [high,rawEq]
    exact read _ hz _ ⟨_,refl _,(P.tile i).openTile_subset_closedTile hi⟩
  intro z hz u hu near
  obtain ⟨i,hi⟩ := (ok _ hu).2.1
  have close : d.physical u ∈ disk (d.physical z) 4 :=
    nearby_disk ((d.physical.isometry.dist_eq u z).trans_le near)
  exact (read _ hu i ⟨_,refl _,hi⟩).trans (read _ hz i ⟨_,close,hi⟩).symm

end SquarePacking.WastedSpace.SharpWaste.Gap
