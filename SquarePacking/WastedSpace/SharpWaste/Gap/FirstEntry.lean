module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Expansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Speed of first entry on an observed interval
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

variable (J : ℕ → Set ℝ)

/-- First observation containing a point. The observations need not be nested. -/
def First (x : ℝ) (i : ℕ) := x ∈ J i ∧ ∀ j < i, x ∉ J j

theorem first_exists {x : ℝ} {n : ℕ} (h : x ∈ J n) : ∃ i ≤ n, First J x i := by
  classical
  have p : ∃ i, x ∈ J i := ⟨n,h⟩
  exact ⟨Nat.find p,Nat.find_min' p h,Nat.find_spec p,fun _ => Nat.find_min p⟩

/-- If an interval contains y at time t but not at time k ≤ t,
then y arrived on one of the intervening steps. -/
theorem between_steps {k t : ℕ} (kt : k ≤ t) {y : ℝ} (out : y ∉ J k) (hit : y ∈ J t) :
    y ∈ ⋃ i ∈ Finset.Ico k t, arrivals J i := by
  induction t, kt using Nat.le_induction with
  | base => exact False.elim (out hit)
  | succ t kt ih =>
    by_cases h : y ∈ J t
    · obtain ⟨i,hi,arr⟩ := mem_iUnion₂.mp (ih h)
      exact mem_iUnion₂.mpr ⟨i,Finset.Ico_subset_Ico le_rfl (Nat.le_succ t) hi,arr⟩
    · exact mem_iUnion₂.mpr ⟨t,Finset.mem_Ico.mpr ⟨kt,Nat.lt_succ_self _⟩,hit,h⟩

/-- On the right of a common point, the entire segment between two
new arrivals has been gained since the observation just before the
first one. This works even if part of the segment is withdrawn later. -/
theorem between_entries {n s t : ℕ} {p x y : ℝ}
    (intervals : ∀ i ≤ n, OrdConnected (J i)) (shared : ∀ i ≤ n, p ∈ J i)
    (px : p ≤ x) (xy : x ≤ y) (out : x ∉ J 0)
    (a : First J x s) (b : First J y t) (tn : t ≤ n) :
    s ≤ t ∧ Icc x y ⊆ ⋃ i ∈ Finset.Ico (s-1) t, arrivals J i := by
  have sub := (intervals t tn).out (shared t tn) b.1
  have st : s ≤ t := le_of_not_gt fun h => a.2 _ h (sub ⟨px,xy⟩)
  have ps : 0 < s := Nat.pos_of_ne_zero fun h => out (h ▸ a.1)
  refine ⟨st,?_⟩
  rintro z ⟨xz,zy⟩
  apply between_steps J (by omega) _ (sub ⟨px.trans xz,zy⟩)
  intro hz
  exact a.2 (s-1) (by omega) ((intervals _ (by omega)).out (shared _ (by omega)) hz ⟨px,xz⟩)

/-- All time intervals use the same total growth error. The extra ε
pays for the single step on which x was first observed. -/
theorem first_speed {ε : ℝ} (step : ℕ → Step ε) {n s t : ℕ} {p x y : ℝ}
    (intervals : ∀ i ≤ n, OrdConnected (J i)) (shared : ∀ i ≤ n, p ∈ J i)
    (px : p ≤ x) (xy : x ≤ y) (out : x ∉ J 0)
    (a : First J x s) (b : First J y t) (tn : t ≤ n)
    (growth : ∀ i < n, (step i).turn = some 0)
    (gain : ∀ i < n, volume (arrivals J i) ≤ ENNReal.ofReal (step i).gain) :
    y - x ≤ t * ε - s * ε + ε + ∑ i ∈ Finset.range n, ((step i).cost + (step i).error) := by
  obtain ⟨st,sub⟩ := between_entries J intervals shared px xy out a b tn
  have ps : 0 < s := Nat.pos_of_ne_zero fun h => out (h ▸ a.1)
  let A := Finset.Ico (s-1) t
  have inside : A ⊆ Finset.range n := fun _ hi =>
    Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 tn)
  have dist : y - x ≤ ∑ i ∈ A, (step i).gain := by
    apply (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => (step i).positive)).mp
    rw [← Real.volume_Icc, ENNReal.ofReal_sum_of_nonneg fun i _ => (step i).positive]
    exact (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun i hi => gain _ (Finset.mem_range.mp (inside hi))))
  have h := (abs_le.mp (growth_time _ step A inside fun i hi =>
    growth _ (Finset.mem_range.mp (inside hi)))).2
  dsimp [A] at h dist ⊢
  rw [Nat.card_Ico,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one] at h
  linarith only [h,dist]

end SquarePacking.WastedSpace.SharpWaste.Gap
