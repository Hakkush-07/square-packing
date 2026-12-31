module

public import SquarePacking.SquareCovering.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing a slowly varying test on rows of low total cost -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace SquarePacking.SquareCovering

namespace Rigidity

/-- Consecutive blocks of rows. Half-open intervals charge cuts once. -/
def block (S : ℝ) (j : ℕ) := Ioc (j * S) (j * S + S)

theorem blocks_disjoint {S : ℝ} (hs : 0 < S) :
    Pairwise fun i j => Disjoint (block S i) (block S j) := by
  have aux (i j : ℕ) (lt : i < j) : Disjoint (block S i) (block S j) := by
    have le : (i : ℝ) + 1 ≤ j := by exact_mod_cast lt
    refine disjoint_left.mpr fun y hy hy' => ?_
    linarith only [mul_le_mul_of_nonneg_right le hs.le, hy.2, hy'.1]
  intro i j ne
  exact (lt_or_gt_of_ne ne).elim (aux i j) (fun h => (aux j i h).symm)

theorem block_mass {S : ℝ} (hs : 0 < S) (j : ℕ) :
    volume.real (block S j) = S := by
  simp [block, Real.volume_real_Ioc, max_eq_left hs.le]

/-- One on the middle half and zero at either end. -/
def bump (S : ℝ) (j : ℕ) (y : ℝ) :=
  max 0 (min 1 (4 / S * min (y - j * S) (j * S + S - y)))

def cutoff (S : ℝ) (s : Finset ℕ) (y : ℝ) := ⨆ j : s, bump S j y

variable {S : ℝ} {s : Finset ℕ}

theorem cutoff_range (S : ℝ) (s : Finset ℕ) (y : ℝ) :
    cutoff S s y ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.iSup_nonneg fun _ => le_max_left ..,
    Real.iSup_le (fun _ => max_le zero_le_one (min_le_left ..)) zero_le_one⟩

theorem bump_le {j : ℕ} (hj : j ∈ s) (y : ℝ) : bump S j y ≤ cutoff S s y :=
  le_ciSup (f := fun k : s => bump S k y) (finite_range _).bddAbove ⟨j, hj⟩

theorem cutoff_lip (hs : 0 < S) (s : Finset ℕ) :
    LipschitzWith ⟨4 / S, by positivity⟩ (cutoff S s) := by
  apply LipschitzWith.of_le_add_mul
  intro x y
  have c := (cutoff_range S s y).1
  change cutoff S s x ≤ cutoff S s y + 4 / S * dist x y
  have pos : 0 ≤ 4 / S * dist x y := by positivity
  apply Real.iSup_le _ (add_nonneg c pos)
  intro j
  have h := bump_le (S := S) j.property y
  apply max_le (add_nonneg c pos)
  apply le_trans _ (add_le_add_left (le_trans (le_max_right _ _) h) _)
  have d := abs_le.mp (show |x - y| ≤ dist x y from (Real.dist_eq x y).symm.le)
  rw [← min_add_add_right]
  apply le_min
  · exact (min_le_left ..).trans (le_add_of_nonneg_right pos)
  apply (min_le_right _ _).trans
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← min_add_add_right]
  exact le_min ((min_le_left ..).trans (by linarith only [d.2]))
    ((min_le_right ..).trans (by linarith only [d.1]))

theorem cutoff_support (hs : 0 < S) {y : ℝ} (hy : 0 < cutoff S s y) :
    ∃ j ∈ s, y ∈ block S j := by
  by_contra! miss
  apply hy.not_ge
  apply Real.iSup_le _ le_rfl
  intro j
  apply max_le le_rfl
  apply (min_le_right _ _).trans
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  have h := miss j j.property
  simp only [block, mem_Ioc, not_and] at h
  rcases le_or_gt y (j.val * S) with a | a
  · exact (min_le_left ..).trans (sub_nonpos.mpr a)
  · exact (min_le_right ..).trans (sub_nonpos.mpr (not_le.mp (h a)).le)

private theorem bump_area (hs : 0 < S) {j : ℕ} (hj : j ∈ s) :
    S / 2 ≤ ∫ y in block S j, cutoff S s y := by
  let a := j * S
  let I := Ioc (a + S / 4) (a + 3 * S / 4)
  have sub : I ⊆ block S j := fun _ h =>
    ⟨lt_trans (lt_add_of_pos_right _ (by positivity : 0 < S / 4)) h.1,
     h.2.trans (by unfold a; linarith)⟩
  have hi : IntegrableOn (cutoff S s) (block S j) :=
    ((cutoff_lip hs s).continuous.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h := setIntegral_mono_on (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne)
    (hi.mono_set sub) measurableSet_Ioc (by
      intro y hy
      apply le_trans _ (bump_le hj y)
      apply le_trans _ (le_max_right _ _)
      apply le_min le_rfl
      rw [div_mul_eq_mul_div, le_div_iff₀ hs, one_mul, ← div_le_iff₀' (by norm_num : (0 : ℝ) < 4)]
      apply le_min <;> dsimp only [a] at * <;> linarith only [hy.1, hy.2])
  rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc] at h
  exact (le_trans (by linarith : S / 2 ≤ a + 3 * S / 4 - (a + S / 4))
    ((le_max_left _ _).trans h)).trans
    (setIntegral_mono_set hi (ae_of_all _ fun y => (cutoff_range S s y).1)
      (ae_of_all _ fun _ hp => sub hp))

theorem cutoff_mass (hs : 0 < S) {L : ℝ} (sub : ∀ j ∈ s, block S j ⊆ Icc 0 L) :
    s.card * (S / 2) ≤ ∫ y in Icc 0 L, cutoff S s y := by
  have hi : IntegrableOn (cutoff S s) (Icc 0 L) :=
    (cutoff_lip hs s).continuous.integrableOn_Icc
  have h := setIntegral_mono_set hi (ae_of_all _ fun y => (cutoff_range S s y).1)
    (ae_of_all _ fun _ hp => iUnion₂_subset sub hp)
  rw [integral_biUnion_finset s (s := block S) (fun _ _ => measurableSet_Ioc)
    (fun _ _ _ _ ne => blocks_disjoint hs ne) (fun i hi' => hi.mono_set (sub i hi'))] at h
  simpa using (Finset.sum_le_sum (s := s) (fun j hj => bump_area hs hj)).trans h

end Rigidity

end SquarePacking.SquareCovering
