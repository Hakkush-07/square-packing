module

public import SquarePacking.Deficiency.ColumnPitch.Section
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From the actual tiles of a column to unit intervals -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.ColumnPitch

open StripCover

variable {k n : ℕ} {X x l u m τ b d : ℝ} {P : Packing (Fin n) k k} {S : Finset (Fin n)}

/-- The assumptions refer to an unordered set of actual tiles. The
membership condition is only required on the central half of the column. -/
structure Column (P : Packing (Fin n) k k) (S : Finset (Fin n)) (X l u m τ b d : ℝ) : Prop where
  inside : middle X ×ˢ Icc l u ⊆ rect k k
  hit : ∀ i x y, x ∈ middle X → y ∈ Icc l u → (x, y) ∈ (P.tile i).openTile → i ∈ S
  small : m ≤ 1 / 16
  cap : τ ≤ m
  nb : |b| ≤ 2 * τ
  nd : 0 ≤ d
  center : ∀ i ∈ S, |(P.tile i).center.1 - X| ≤ m
  angle : ∀ i ∈ S, (P.tile i).inclination ≤ τ
  near : ∀ i ∈ S, |slope (P.tile i) - b| ≤ d

/-- A single payment for all ends removed on the line. -/
def gap (P : Packing (Fin n) k k) (S : Finset (Fin n)) (X l u : ℝ) :=
  2 * area P X l u + ∑ i ∈ S, (P.tile i).inclination ^ 2

theorem gap_nn (P : Packing (Fin n) k k) (S : Finset (Fin n)) (X l u : ℝ) :
    0 ≤ gap P S X l u :=
  add_nonneg (mul_nonneg zero_le_two measureReal_nonneg)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem center_range (hx : x ∈ middle X) : |x - X| ≤ 1 / 4 := by
  obtain ⟨left, right⟩ := hx
  exact abs_le.mpr ⟨by linarith, by linarith⟩

namespace Column

variable (D : Column P S X l u m τ b d)
include D

theorem tiny {i : Fin n} (hi : i ∈ S) : (P.tile i).inclination ≤ 1 / 16 :=
  ((D.angle i hi).trans D.cap).trans D.small

theorem core (hx : x ∈ middle X) {i : Fin n} (hi : i ∈ S) :
    |x - (P.tile i).center.1| ≤ 3 / 8 := by
  apply (abs_sub_le _ X _).trans
  rw [abs_sub_comm X]
  linarith only [center_range hx, D.center i hi, D.small]

private theorem residual (hx : x ∈ middle X) :
    volume.real (missing S (fun i => start (P.tile i) x) l u) ≤
      volume.real (missed P x l u) + ∑ i ∈ S, (P.tile i).inclination ^ 2 := by
  let ends := fun i => outer (P.tile i) x \ unit (start (P.tile i) x)
  have sub : missing S (fun i => start (P.tile i) x) l u ⊆
      missed P x l u ∪ ⋃ i ∈ S, ends i := by
    rintro y ⟨hy, miss⟩
    by_cases covered : y ∈ ⋃ i, Prod.mk x ⁻¹' (P.tile i).openTile
    · obtain ⟨i, hi⟩ := mem_iUnion.mp covered
      have mem := D.hit i x y hx hy hi
      exact Or.inr (mem_iUnion₂.mpr ⟨i, mem, chord_outer (D.tiny mem) hi,
        fun h => miss (mem_iUnion₂.mpr ⟨i, mem, h⟩)⟩)
    exact Or.inl ⟨hy, covered⟩
  have fe : volume (⋃ i ∈ S, ends i) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (measure_biUnion_finset_le S ends)
    exact ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top_of_subset sdiff_subset
      measure_Ioo_lt_top.ne
  refine (measureReal_mono sub (measure_union_ne_top
    (measure_ne_top_of_subset sdiff_subset measure_Icc_lt_top.ne) fe)).trans
    ((measureReal_union_le ..).trans (add_le_add le_rfl ?_))
  apply (measureReal_biUnion_finset_le S ends).trans
  exact Finset.sum_le_sum fun i _ => (ends_length (P.tile i) x).le

theorem section_line :
    ∃ x ∈ middle X, Line S (fun i => start (P.tile i) x) l u (gap P S X l u) := by
  obtain ⟨x, hx, cost⟩ := one_line (P := P) D.inside
  refine ⟨x, hx, ?_, (D.residual hx).trans (add_le_add cost le_rfl)⟩
  intro i hi j hj hne
  exact disjoint_left.mpr fun _ hp hq => disjoint_left.mp (P.disjoint hne)
    (core_inside (D.tiny hi) (D.core hx hi) hp) (core_inside (D.tiny hj) (D.core hx hj) hq)

end Column

end SquarePacking.Deficiency.ColumnPitch
