module

public import SquarePacking.Covering.Sparse.Scales

/-! # The common orientation list

The two signs of each tilt are available on every board up to the
horizon N. Count a coincident orientation only once. As in the lower
bound, the upright orientation is available for free.
-/

@[expose] public section
noncomputable section

open Finset

namespace SquarePacking.Covering.Sparse

def sines (N : ℕ) := (levels N).biUnion fun j => magnitudes (1 / size j) (radix j)

def positive (s : ℝ) := orientation (Real.arcsin s)
def negative (s : ℝ) := orientation (-Real.arcsin s)

open Classical in
def angles (N : ℕ) := ((sines N |>.image positive) ∪ (sines N |>.image negative)).erase 0

theorem sines_mono : Monotone sines :=
  fun _ _ h => biUnion_subset_biUnion_of_subset_left _ (levels_mono h)

theorem angles_mono : Monotone angles := by
  classical
  intro M N h θ mem
  rw [angles, mem_erase] at mem ⊢
  exact ⟨mem.1, union_subset_union ((image_mono _) (sines_mono h))
    ((image_mono _) (sines_mono h)) mem.2⟩

theorem upright_not_mem (N : ℕ) : (0 : Real.Angle) ∉ angles N := by
  classical
  exact notMem_erase _ _

theorem both_signs {N : ℕ} {s : ℝ} (h : s ∈ sines N) :
    positive s ∈ withUpright (angles N) ∧ negative s ∈ withUpright (angles N) := by
  classical
  have includeTilt (θ) (mem : θ ∈ ((sines N).image positive ∪ (sines N).image negative)) :
      θ ∈ withUpright (angles N) := by
    by_cases zero : θ = 0
    · exact Or.inl zero
    · exact Or.inr (mem_erase.mpr ⟨zero, mem⟩)
  exact ⟨includeTilt _ (mem_union_left _ (mem_image_of_mem _ h)),
    includeTilt _ (mem_union_right _ (mem_image_of_mem _ h))⟩

theorem sines_range {N : ℕ} {s : ℝ} (h : s ∈ sines N) : 0 < s ∧ s ≤ 1 / 2 := by
  obtain ⟨j, hj, mem⟩ := mem_biUnion.mp h
  have pos := size_pos j
  have small := (mem_levels.mp hj).1
  exact magnitudes_range (by positivity) (by gcongr) (radix_pos j) mem

theorem angle_bound {N : ℕ} {θ : Real.Angle} (h : θ ∈ angles N) :
    ∃ t : ℝ, |t| ≤ Real.pi / 6 ∧ orientation t = θ := by
  classical
  have le (s : ℝ) (mem : s ∈ sines N) : |Real.arcsin s| ≤ Real.pi / 6 := by
    obtain ⟨pos, up⟩ := sines_range mem
    have bound := Real.arcsin_le_arcsin (up.trans_eq Real.sin_pi_div_six.symm)
    have pi := Real.pi_pos
    rwa [Real.arcsin_sin (by linarith : -(Real.pi / 2) ≤ Real.pi / 6) (by linarith),
      ← abs_of_nonneg (Real.arcsin_nonneg.mpr pos.le)] at bound
  unfold angles at h
  rcases mem_union.mp (mem_erase.mp h).2 with a | a
  · obtain ⟨s, mem, eq⟩ := mem_image.mp a
    exact ⟨_, le s mem, eq⟩
  · obtain ⟨s, mem, eq⟩ := mem_image.mp a
    exact ⟨-Real.arcsin s, by rw [abs_neg]; exact le s mem, eq⟩

theorem angles_card {N : ℕ} (hN : 2 ≤ N) :
    ((angles N).card : ℝ) ≤ 38 * (1 + logCount N) := by
  classical
  have n : (sines N).card ≤ (levels N).card * 19 := by
    unfold sines
    refine card_biUnion_le.trans ?_
    simpa using (sum_le_sum (s := levels N) (fun j _ => magnitudes_card (1 / size j) (radix j)))
  have count : (angles N).card ≤ 38 * (levels N).card := by
    unfold angles
    refine card_erase_le.trans ((card_union_le ..).trans ?_)
    exact (Nat.add_le_add (card_image_le.trans n) (card_image_le.trans n)).trans (by omega)
  have bound : ((angles N).card : ℝ) ≤ 38 * (levels N).card := by exact_mod_cast count
  exact bound.trans (by gcongr; exact levels_card hN)

end SquarePacking.Covering.Sparse
