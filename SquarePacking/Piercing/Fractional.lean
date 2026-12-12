module

public import SquarePacking.Piercing.Numbers

/-! # Fractional piercing by finite Borel measures

Only the restriction of a measure to the container matters. We charge its
total mass, so putting mass outside the container cannot lower the infimum.
-/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing

open HypercubePacking MeasureTheory
open scoped ENNReal

variable {d n : ℕ} {x L : ℝ}

/-- The measure gives every closed tile mass at least one. -/
def IsFractionalCover (L : ℝ) (μ : Measure (Point d)) : Prop :=
  μ Set.univ < ∞ ∧ ∀ q : UnitCube d, q.closedTile ⊆ container d L → 1 ≤ μ q.closedTile

/-- Infimum of the total masses of fractional covers. -/
def fractionalNumber (d : ℕ) (L : ℝ) : ℝ≥0∞ :=
  ⨅ μ : Measure (Point d), ⨅ _ : IsFractionalCover L μ, μ Set.univ

theorem IsFractionalCover.bound {μ : Measure (Point d)} (h : IsFractionalCover L μ) :
    fractionalNumber d L ≤ μ Set.univ :=
  iInf_le_of_le μ (iInf_le _ h)

/-- A cover with demand m can be divided by m. -/
theorem fractionalNumber_le_of_mass (μ : Measure (Point d)) {m : ℕ} (hm : 0 < m)
    (hμ : μ Set.univ < ∞)
    (hit : ∀ q : UnitCube d, q.closedTile ⊆ container d L → (m : ℝ≥0∞) ≤ μ q.closedTile) :
    fractionalNumber d L ≤ μ Set.univ / m := by
  have hn : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm.ne'
  have h : IsFractionalCover L ((m : ℝ≥0∞)⁻¹ • μ) := by
    constructor
    · rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hn)) hμ
    intro q hq
    rw [smul_apply, smul_eq_mul]
    exact (ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _)).symm.le.trans
      (mul_le_mul_of_nonneg_left (hit q hq) (by positivity))
  simpa only [smul_apply, smul_eq_mul, ENNReal.div_eq_inv_mul] using h.bound

/-- The counting measure on indexed marks, counting repetitions. -/
def markMeasure {α : Type*} [Fintype α] (f : α → Point d) : Measure (Point d) :=
  ∑ i, Measure.dirac (f i)

theorem markMeasure_apply {α : Type*} [Fintype α] (f : α → Point d) (s : Set (Point d))
    [DecidablePred (fun i => f i ∈ s)] :
    markMeasure f s = ((Finset.univ.filter fun i => f i ∈ s).card : ℝ≥0∞) := by
  rw [markMeasure, sum_apply, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.dirac_apply]
  split <;> simp_all

@[simp] theorem markMeasure_univ {α : Type*} [Fintype α] (f : α → Point d) :
    markMeasure f Set.univ = Fintype.card α := by
  classical
  simp [markMeasure_apply]

theorem fractionalNumber_le_closedNumber (d : ℕ) (L : ℝ) :
    fractionalNumber d L ≤ closedNumber d L := by
  obtain ⟨S, hs, hc⟩ := closedNumber_attained d L
  let f := fun p : S => p.val
  have h : IsFractionalCover L (markMeasure f) := by
    refine ⟨by simp, ?_⟩
    intro q hq
    obtain ⟨p, hp, hit⟩ := hs q hq
    classical
    rw [markMeasure_apply]
    have hmem : (⟨p, hp⟩ : S) ∈ Finset.univ.filter (fun i => f i ∈ q.closedTile) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit⟩
    exact_mod_cast (Finset.card_pos.mpr ⟨_, hmem⟩)
  simpa [hc] using h.bound

/-- Volume restricted to the box has mass one on each tile. -/
theorem fractionalNumber_le_volume (d : ℕ) (L : ℝ) :
    fractionalNumber d L ≤ ENNReal.ofReal L ^ d := by
  have h : IsFractionalCover L (volume.restrict (container d L)) := by
    constructor
    · rw [Measure.restrict_apply_univ, volume_container]
      exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
    intro q hq
    rw [Measure.restrict_apply q.isClosed_closedTile.measurableSet,
      Set.inter_eq_left.mpr hq, q.volume_closedTile]
  simpa only [Measure.restrict_apply_univ, volume_container] using h.bound

/-- Disjoint closed tiles pay for distinct units of mass. -/
theorem packing_le_fractionalNumber {ι : Type*} [Fintype ι] (P : Packing d ι x) (hx : 0 ≤ x)
    (hlt : x < L) : (Fintype.card ι : ℝ≥0∞) ≤ fractionalNumber d L := by
  obtain ⟨_, _, hy, Q, hd⟩ := P.exists_closed_disjoint hx hlt
  refine le_iInf fun μ => le_iInf fun h => ?_
  calc
    _ = ∑ _i : ι, (1 : ℝ≥0∞) := by simp
    _ ≤ ∑ i, μ (Q.tile i).closedTile := Finset.sum_le_sum fun i _ => h.2 _
      ((Q.contained i).trans (Set.Icc_subset_Icc le_rfl (fun _ => hy.le)))
    _ = μ (⋃ i, (Q.tile i).closedTile) := by
      rw [measure_iUnion hd (fun i => (Q.tile i).isClosed_closedTile.measurableSet), tsum_fintype]
    _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)

theorem le_fractionalNumber_of_minimumSide_lt [NeZero d] (h : minimumSide d n < L) :
    (n : ℝ≥0∞) ≤ fractionalNumber d L := by
  obtain ⟨_, ⟨hx, ⟨P⟩⟩, hlt⟩ := minimumSide_lt_iff.mp h
  simpa using packing_le_fractionalNumber P hx hlt

theorem grid_le_fractionalNumber (d : ℕ) {m : ℕ} (h : (m : ℝ) < L) :
    (m : ℝ≥0∞) ^ d ≤ fractionalNumber d L := by
  simpa using packing_le_fractionalNumber (integerGrid d m) (Nat.cast_nonneg _) h

end SquarePacking.Piercing
