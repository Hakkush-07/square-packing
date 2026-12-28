module

public import SquarePacking.WastedSpace.SharpWaste.Charging.GridRun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Stitching a staggered pair across its seed

The two runs may start with either normal order.  Use integers for
the common index, with the right upper neighbor offset by p.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {X Y θ : ι → ℝ} {i j : ι} {u z t ρ σ B : ℝ}

def Grid (X Y : ι → ℝ) (A : Finset ι) (u z h y B : ℝ) :=
  ∀ k : ℤ, h + k ∈ Icc (u + 1) (z - 1) →
    ∃ i ∈ A, |X i - (h + k)| ≤ B ∧ |Y i - y| ≤ B

structure Grids (X Y θ : ι → ℝ) (A : Finset ι) (u z t ρ B h p : ℝ) : Prop where
  total : (∑ i ∈ A, θ i) ≤ 2 * B
  spacing : p ∈ Icc ρ (1 - ρ)
  lower : Grid X Y A u z h (t - 1 / 2) B
  upper : Grid X Y A u z (h + p) (t + 1 / 2) B

private theorem image_cost [DecidableEq ι] (nn : ∀ i, 0 ≤ θ i) (n : ℕ) (f : ℕ → ι) :
    (∑ i ∈ (Finset.range n).image f, θ i) ≤ ∑ k ∈ Finset.range n, θ (f k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.range_add_one, Finset.image_insert]
    by_cases h : f n ∈ (Finset.range n).image f
    · rw [Finset.insert_eq_of_mem h]
      linarith [nn (f n)]
    rw [Finset.sum_insert h, add_comm]
    exact add_le_add_left ih _

theorem Persistence.grids (R : Persistence X Y θ i j u z t ρ σ B)
    (S : Seed X Y i j u z t ρ σ) (nn : ∀ i, 0 ≤ θ i) :
    ∃ A h p, Grids X Y θ A u z t ρ B h p := by
  classical
  obtain ⟨n,f,fi,fj,F⟩ := R.right
  obtain ⟨m,g,gj,gi,G⟩ := R.left
  let U := (Finset.range n).image f
  let V := (Finset.range m).image g
  have total : (∑ k ∈ U ∪ V, θ k) ≤ 2 * B := by
    have a : (∑ k ∈ U, θ k) ≤ B := (image_cost nn n f).trans F.angle
    have b : (∑ k ∈ V, θ k) ≤ B := (image_cost nn m g).trans G.angle
    linarith only [a, b, Finset.sum_union_inter (s₁ := U) (s₂ := V) (f := θ),
      Finset.sum_nonneg (s := U ∩ V) fun k _ => nn k]
  have both {l r : ℕ} (hl : l ≤ 1) (hr : r ≤ 1) (eq : f l = g r)
      (sg : (-1 : ℝ)^r = -(-1)^l) :
      Grid X Y (U ∪ V) u z (X (f l)) (t - ((-1 : ℝ)^l * σ) / 2) B := by
    intro k hk
    rcases k with k | k
    · obtain ⟨a,ha,x,y⟩ := F.grid hl k hk.2
      exact ⟨f a, Finset.mem_union_left _ (Finset.mem_image_of_mem f
        (Finset.mem_range.mpr ha)), x, y⟩
    have lo := hk.1
    rw [eq] at lo ⊢
    simp only [Int.cast_negSucc] at lo ⊢
    obtain ⟨a,ha,x,y⟩ := G.grid hr (k+1) (by linarith only [lo])
    refine ⟨g a, Finset.mem_union_right _ (Finset.mem_image_of_mem g
      (Finset.mem_range.mpr ha)), ?_, ?_⟩
    · exact abs_le.mpr (by constructor <;> linarith [abs_le.mp x])
    rwa [sg, neg_mul_neg] at y
  have a := both (l := 0) (r := 1) (by decide) le_rfl (fi.trans gi.symm) (by norm_num)
  have b := both (l := 1) (r := 0) le_rfl (by decide) (fj.trans gj.symm) (by norm_num)
  rw [fi, pow_zero, one_mul] at a
  rw [fj, pow_one, neg_one_mul] at b
  rcases eq_or_eq_neg_of_abs_eq S.sign with rfl | rfl
  · refine ⟨_, X i, X j - X i, total, S.off, a, ?_⟩
    simpa [neg_div] using b
  refine ⟨_, X j, 1 - (X j - X i), total,
    ⟨by linarith [S.off.2], by linarith [S.off.1]⟩, by simpa using b, ?_⟩
  intro k hk
  have eq : X j + (1 - (X j - X i)) + k = X i + ((k+1 : ℤ) : ℝ) := by push_cast; ring
  rw [eq] at hk ⊢
  simpa [neg_div] using a _ hk

end SquarePacking.WastedSpace.SharpWaste.Charging
