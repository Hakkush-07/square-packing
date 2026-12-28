module

public import SquarePacking.WastedSpace.SharpWaste.Gap.EntryDelay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # First-entry delay for either edge of a growing interval -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

/-- Before either endpoint has arrived, the interval is disjoint from
the segment between them. A shared point rules out an isolated interval
strictly inside the segment. Either endpoint may arrive first. -/
theorem segment_arrivals (I : ℕ → Set ℝ) {g s t : ℕ} {x y p : ℝ}
    (intervals : ∀ j ≤ g, OrdConnected (I j)) (shared : ∀ j ≤ g, p ∈ I j)
    (off : Disjoint (Icc x y) (I 0)) (xy : x ≤ y)
    (a : First I x s) (hs : s ≤ g) (b : First I y t) (ht : t ≤ g) :
    0 < min s t ∧ Icc x y ⊆ ⋃ j ∈ Finset.Ico (min s t - 1) (max s t), arrivals I j := by
  have ps : 0 < s := Nat.pos_of_ne_zero fun h =>
    disjoint_left.mp off (left_mem_Icc.mpr xy) (h ▸ a.1)
  have pt : 0 < t := Nat.pos_of_ne_zero fun h =>
    disjoint_left.mp off (right_mem_Icc.mpr xy) (h ▸ b.1)
  let k := min s t - 1
  have hk : k ≤ g := by unfold k; omega
  have early : k < s ∧ k < t := by unfold k; omega
  have outside : p ≤ x ∨ y ≤ p := by
    by_contra! h
    exact disjoint_left.mp off ⟨h.1.le,h.2.le⟩ (shared 0 (Nat.zero_le g))
  refine ⟨lt_min ps pt,?_⟩
  rintro z ⟨xz,zy⟩
  have out : z ∉ I k := by
    intro mem
    rcases outside with h|h
    · exact a.2 k early.1 ((intervals k hk).out (shared k hk) mem ⟨h,xz⟩)
    exact b.2 k early.2 ((intervals k hk).out mem (shared k hk) ⟨zy,h⟩)
  rcases le_total p z with h|h
  · have visit := (intervals t ht).out (shared t ht) b.1 (show z ∈ Icc p y from ⟨h,zy⟩)
    exact (iUnion₂_mono' fun j hj => ⟨j,Finset.Ico_subset_Ico le_rfl (le_max_right s t) hj,
      Subset.rfl⟩) (between_steps I early.2.le out visit)
  have visit := (intervals s hs).out a.1 (shared s hs) (show z ∈ Icc x p from ⟨xz,h⟩)
  exact (iUnion₂_mono' fun j hj => ⟨j,Finset.Ico_subset_Ico le_rfl (le_max_left s t) hj,
    Subset.rfl⟩) (between_steps I early.1.le out visit)

/-- A short step and a single error budget per block suffice for all
opposite-quarter pairs. The window width and gains are in physical units. -/
theorem front_delay (I : ℕ → Set ℝ) {g : ℕ} {κ b d w z : ℝ}
    (pd : 0 < d) (nk : 0 ≤ κ) (pw : 0 < w) (fine : 1 / d ≤ b ^ 2 / 128)
    (width : b ^ 2 / 32 ≤ κ * (w / 2))
    (intervals : ∀ j ≤ g, OrdConnected (I j))
    (loss : (∑ k ∈ Finset.range g, volume (deletions I k)) < volume (I 0))
    (speed : ∀ A ⊆ Finset.range g, ENNReal.ofReal κ * (∑ k ∈ A, volume (arrivals I k)) ≤
      ENNReal.ofReal (A.card / d + b ^ 2 / 128))
    (off : Disjoint (Icc z (z + w)) (I 0)) (inside : Icc z (z + w) ⊆ I g) :
    separatedEntries I g d b w z := by
  have live : ¬ I 0 ⊆ changes (deletions I) g := fun sub =>
    loss.not_ge ((measure_mono sub).trans (measure_biUnion_finset_le _ _))
  obtain ⟨p,hp,alive⟩ := not_subset.mp live
  have shared (i : ℕ) (hi : i ≤ g) : p ∈ I i := survives I alive (Nat.zero_le _) hi hp
  rintro ⟨u,v⟩ ⟨⟨u₀,u₁⟩,⟨v₀,v₁⟩⟩
  change 0 ≤ u at u₀
  change u ≤ w / 4 at u₁
  change 3 * w / 4 ≤ v at v₀
  change v ≤ w at v₁
  have xy : z + u ≤ z + v := by linarith
  have sub : Icc (z + u) (z + v) ⊆ Icc z (z + w) := Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨s,hs,a⟩ := first_exists I (inside (sub (left_mem_Icc.mpr xy)))
  obtain ⟨t,ht,c⟩ := first_exists I (inside (sub (right_mem_Icc.mpr xy)))
  refine ⟨s,hs,t,ht,a,c,?_⟩
  obtain ⟨pos,cover⟩ := segment_arrivals I intervals shared (off.mono_left sub) xy a hs c ht
  let A := Finset.Ico (min s t - 1) (max s t)
  have inc : A ⊆ Finset.range g := fun _ hj =>
    Finset.mem_range.mpr ((Finset.mem_Ico.mp hj).2.trans_le (max_le hs ht))
  have mass : volume (Icc (z + u) (z + v)) ≤ ∑ k ∈ A, volume (arrivals I k) :=
    (measure_mono cover).trans (measure_biUnion_finset_le _ _)
  rw [Real.volume_Icc] at mass
  have cost := (mul_le_mul_right mass _).trans (speed A inc)
  rw [← ENNReal.ofReal_mul nk,ENNReal.ofReal_le_ofReal_iff (by positivity)] at cost
  have count : (A.card : ℝ) = |(t : ℝ) - s| + 1 := by
    unfold A
    rw [Nat.card_Ico,Nat.cast_sub (by omega),Nat.cast_sub (show 1 ≤ min s t from pos),Nat.cast_one]
    rcases le_total s t with h|h
    · rw [min_eq_left h,max_eq_right h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
      ring
    rw [min_eq_right h,max_eq_left h,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  rw [count,add_div] at cost
  linarith only [cost,width,fine,
    mul_le_mul_of_nonneg_left (by linarith : w / 2 ≤ z + v - (z + u)) nk]

end SquarePacking.WastedSpace.SharpWaste.Gap
