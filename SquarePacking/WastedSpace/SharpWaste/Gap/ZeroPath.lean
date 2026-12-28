module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FlightMiss
import Mathlib.Tactic.Linarith

/-! # Stopping a path before it reaches a zero region -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Interval

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

/-- A path approaching a set from distance at least one meets the
half-unit level before it enters the set, in either time direction. -/
private theorem first_half {P : ℝ → Point} (cont : Continuous P)
    {A : Set Point} {a b : ℝ} (away : P a ∉ Metric.thickening 1 A)
    (hit : ∃ t ∈ uIcc a b, P t ∈ A) :
    ∃ c ∈ uIcc a b, P c ∈ Metric.thickening 1 A ∧ ∀ t ∈ uIcc a c, P t ∉ A := by
  obtain ⟨t,ht,mem⟩ := hit
  have ne : A.Nonempty := ⟨_,mem⟩
  let f := fun z => Metric.infDist (P z) A
  have cf : Continuous f := (Metric.continuous_infDist_pt A).comp cont
  have far : 1 ≤ f a := not_lt.mp (mt (Metric.mem_thickening_iff_infDist_lt ne).mpr away)
  have reach (u : ℝ) (hu : P u ∈ A) : ∃ v ∈ uIcc a u, f v = 1 / 2 := by
    have small : f u = 0 := Metric.infDist_zero_of_mem hu
    exact intermediate_value_uIcc cf.continuousOn (mem_uIcc.mpr
      (Or.inr ⟨by linarith,by linarith⟩))
  obtain ⟨w,hw,ew⟩ := reach t mem
  have compact : IsCompact (uIcc a b ∩ {z | f z = 1 / 2}) :=
    isCompact_uIcc.inter_right (isClosed_eq cf continuous_const)
  obtain ⟨c,⟨hc,ec⟩,least⟩ := compact.exists_isMinOn
    ⟨w,uIcc_subset_Icc left_mem_uIcc ht hw,ew⟩
    (show ContinuousOn (fun z => |z - a|) _ from
      (continuous_id.sub continuous_const).abs.continuousOn)
  change f c = 1 / 2 at ec
  refine ⟨c,hc,(Metric.mem_thickening_iff_infDist_lt ne).mpr
    (show f c < 1 by linarith),?_⟩
  intro u hu inside
  have diff : u ≠ c := by
    rintro rfl
    have e : f u = 0 := Metric.infDist_zero_of_mem inside
    linarith
  obtain ⟨v,hv,eq⟩ := reach u inside
  have small := abs_sub_left_of_mem_uIcc hv
  have low : |c - a| ≤ |v - a| :=
    least ⟨uIcc_subset_Icc left_mem_uIcc hc (uIcc_subset_Icc left_mem_uIcc hu hv),eq⟩
  have lt : |u - a| < |c - a| := by
    rcases mem_uIcc.mp hu with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h.1),abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
      linarith only [lt_of_le_of_ne h.2 diff]
    rw [abs_of_nonpos (sub_nonpos.mpr h.2),abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
    linarith only [lt_of_le_of_ne h.1 (Ne.symm diff)]
  exact lt.not_ge (low.trans small)

/-- The change of a nonnegative field along the whole path can be
witnessed on one subinterval missing A. If the path enters A, start from
the larger endpoint and stop as soon as the field is known to be zero. -/
theorem zero_path {P : ℝ → Point} (cont : Continuous P)
    {A : Set Point} {G : Point → ℝ} (nn : ∀ z, 0 ≤ G z)
    (zero : ∀ z ∈ Metric.thickening 1 A, G z = 0) (a b : ℝ) :
    G (P a) = G (P b) ∨ ∃ v ∈ uIcc a b, ∃ u ∈ uIcc a b,
      (∀ t ∈ uIcc u v, P t ∉ A) ∧ |G (P a) - G (P b)| ≤ |G (P v) - G (P u)| := by
  have one (l r : ℝ) (lt : G (P r) < G (P l)) :
      ∃ c ∈ uIcc l r, (∀ t ∈ uIcc l c, P t ∉ A) ∧
        |G (P l) - G (P r)| ≤ |G (P c) - G (P l)| := by
    by_cases hit : ∃ t ∈ uIcc l r, P t ∈ A
    · have out : P l ∉ Metric.thickening 1 A :=
        fun h => (nn _).not_gt (lt.trans_eq (zero _ h))
      obtain ⟨c,hc,mem,miss⟩ := first_half cont out hit
      refine ⟨c,hc,miss,?_⟩
      rw [zero _ mem,zero_sub,abs_neg,abs_of_pos (sub_pos.mpr lt),abs_of_nonneg (nn _)]
      exact sub_le_self _ (nn _)
    exact ⟨r,right_mem_uIcc,fun t ht h => hit ⟨t,ht,h⟩,(abs_sub_comm _ _).le⟩
  rcases lt_trichotomy (G (P b)) (G (P a)) with h|h|h
  · obtain ⟨c,hc,m,le⟩ := one a b h
    exact Or.inr ⟨c,hc,a,left_mem_uIcc,m,le⟩
  · exact Or.inl h.symm
  obtain ⟨c,hc,m,le⟩ := one b a h
  rw [uIcc_comm] at hc
  rw [abs_sub_comm] at le
  exact Or.inr ⟨c,hc,b,right_mem_uIcc,m,le⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
