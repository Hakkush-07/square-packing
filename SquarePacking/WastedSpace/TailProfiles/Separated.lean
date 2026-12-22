module

public import SquarePacking.WastedSpace.TailProfiles.Basic
import Mathlib.Tactic.Linarith

/-! # Separated scales and geometric sums -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.TailProfiles

open Real

/-- Successive elements have ratio at least two. -/
def Separated (S : Finset ℝ) := ∀ x ∈ S, ∀ y ∈ S, x < y → 2 * x ≤ y

theorem Separated.subset {S F : Finset ℝ} (h : Separated S) (le : F ⊆ S) :
    Separated F := fun x hx y hy => h x (le hx) y (le hy)

/-- Cover a finite set of positive lengths by half-open dyadic bands, using
actual lengths as upper endpoints. -/
theorem cover (R : Finset ℝ) (pos : ∀ x ∈ R, 0 < x) :
    ∃ S ⊆ R, Separated S ∧ ∀ x ∈ R, ∃ s ∈ S, s < 2 * x ∧ x ≤ s := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl | ne
    · exact ⟨∅, by simp, by simp [Separated], by simp⟩
    let z := R.max' ne
    have hz : z ∈ R := R.max'_mem ne
    have zp := pos z hz
    let T := R.filter (fun t => 2 * t ≤ z)
    have sub : T ⊂ R := by
      refine ⟨Finset.filter_subset .., fun h => ?_⟩
      have := (Finset.mem_filter.mp (h hz)).2
      linarith
    obtain ⟨F, le, sep, all⟩ := ih T sub (fun x hx => pos x (sub.1 hx))
    have bound (x) (hx : x ∈ F) : 2 * x ≤ z := (Finset.mem_filter.mp (le hx)).2
    refine ⟨insert z F, Finset.insert_subset hz (le.trans sub.1), ?_, ?_⟩
    · intro x hx y hy h
      rcases Finset.mem_insert.mp hx with rfl | hx <;>
        rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (lt_irrefl _ h).elim
      · linarith [bound y hy]
      · exact bound x hx
      · exact sep _ hx _ hy h
    · intro x hx
      by_cases h : 2 * x ≤ z
      · obtain ⟨s, hs, a, b⟩ := all x (Finset.mem_filter.mpr ⟨hx, h⟩)
        exact ⟨s, Finset.mem_insert_of_mem hs, a, b⟩
      · exact ⟨z, Finset.mem_insert_self .., not_le.mp h, Finset.le_max' R x hx⟩

/-- Sum a geometrically decreasing majorant, in either order. -/
theorem geometric {S : Finset ℝ} {f : ℝ → ℝ} {B : ℝ} (sep : Separated S)
    (bp : 0 ≤ B) (le : ∀ x ∈ S, f x ≤ B)
    (gap : ∀ x ∈ S, ∀ y ∈ S, 2 * x ≤ y →
      10 * f x ≤ 9 * f y ∨ 10 * f y ≤ 9 * f x) : ∑ x ∈ S, f x ≤ 10 * B := by
  induction S using Finset.strongInductionOn generalizing B with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ne
    · simp [bp]
    obtain ⟨z, hz, top⟩ := Finset.exists_max_image S f ne
    have r := Finset.erase_ssubset hz
    have small (x) (hx : x ∈ S.erase z) : f x ≤ 9 / 10 * B := by
      obtain ⟨diff, mem⟩ := Finset.mem_erase.mp hx
      rcases diff.lt_or_gt with h | h
      · rcases gap x mem z hz (sep x mem z hz h) with g | g <;>
          linarith only [g, top x mem, le z hz]
      · rcases gap z hz x mem (sep z hz x mem h) with g | g <;>
          linarith only [g, top x mem, le z hz]
    have u := ih _ r (sep.subset r.1) (by positivity : 0 ≤ 9 / 10 * B)
      small (fun x hx y hy => gap x (r.1 hx) y (r.1 hy))
    rw [← Finset.sum_erase_add _ f hz]
    linarith only [u, le z hz]

/-- A factor two still gives geometric decay after taking two square roots. -/
theorem fourth_gap {x y : ℝ} (hx : 0 ≤ x) (h : 2 * x ≤ y) :
    10 * √√x ≤ 9 * √√y := by
  have hy : 0 ≤ y := by linarith
  have a : 100 * √x ≤ 81 * √y := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [mul_pow, mul_pow, sq_sqrt hx, sq_sqrt hy]
    linarith
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow, mul_pow, sq_sqrt (sqrt_nonneg _), sq_sqrt (sqrt_nonneg _)]
  linarith

def mass (y : ℝ) := √((√y) ^ 3)

theorem mass_nonneg (y : ℝ) : 0 ≤ mass y := sqrt_nonneg _

theorem mass_mono : Monotone mass :=
  fun _ _ h => sqrt_le_sqrt (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt h) 3)

theorem mass_sum {S : Finset ℝ} (sep : Separated S) (pos : ∀ y ∈ S, 0 < y) (a : ℝ) :
    ∑ y ∈ S, (if y ≤ a then mass y else 0) ≤ 10 * mass a := by
  rw [← Finset.sum_filter]
  apply geometric (sep.subset (Finset.filter_subset ..)) (mass_nonneg _)
    (fun _ hy => mass_mono (Finset.mem_filter.mp hy).2)
  intro x hx y hy h
  have xp := (pos x (Finset.mem_filter.mp hx).1).le
  have hxy : x ≤ y := by linarith
  left
  have e (z) : mass z = √√z * √z := by
    rw [mass, pow_succ' _ 2, Real.sqrt_mul (sqrt_nonneg _), sqrt_sq (sqrt_nonneg _)]
  rw [e, e, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul (fourth_gap xp h) (sqrt_le_sqrt hxy) (sqrt_nonneg _) (by positivity)

end SquarePacking.WastedSpace.TailProfiles
