module

public import SquarePacking.WastedSpace.SharpWaste.Gap.GridSpacing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The sum of all margins uses the height of the band only once -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans

namespace CoverGrid

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}
    {L γ D H W A : ℝ} {N k : ℕ} {c : ℕ → ℝ}

variable {l u y : ℝ} {z : ℕ → ℝ}

theorem band_height (na : 0 ≤ A) (slow : ∀ p, |w p| ≤ A) (hy : y ∈ Icc 0 L)
    (good : ∀ i, z i ∈ Icc l u) {t : ℝ} (ht : t ∈ Icc 0 L) (i j : ℕ) :
    height G (G.label (z i,y)) (G.label (z j,y)) t ≤ u - l + 2 * (A * L) := by
  have close (m) : |G.position t (G.label (z m,y)) - z m| ≤ A * L := by
    have tr := travel G na slow y t (G.label (z m,y))
    rw [show G.position y (G.label (z m,y)) = z m from G.position_label (z m,y)] at tr
    exact tr.trans (mul_le_mul_of_nonneg_left (abs_le.mpr
      ⟨by linarith [ht.1,hy.2],by linarith [ht.2,hy.1]⟩) na)
  unfold height
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (close i)).1,(abs_le.mp (close i)).2,
    (abs_le.mp (close j)).1,(abs_le.mp (close j)).2,(good i).1,(good i).2,
    (good j).1,(good j).2]

theorem total_height (ord : Monotone c ∨ Antitone c) (t : ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, height G (c i) (c (i + 1)) t) = height G (c 0) (c N) t := by
  let f := G.position t ∘ c
  change (∑ i ∈ Finset.range N, |f (i + 1) - f i|) = |f N - f 0|
  have inc := (G.strictMono_position t).monotone
  rcases ord.imp inc.comp inc.comp_antitone with pos | neg
  · have step (i) : |f (i + 1) - f i| = f (i + 1) - f i :=
      abs_of_nonneg (sub_nonneg.mpr (pos (Nat.le_succ i)))
    simp_rw [step]
    rw [Finset.sum_range_sub,abs_of_nonneg (sub_nonneg.mpr (pos (Nat.zero_le N)))]
  have step (i) : |f (i + 1) - f i| = -(f (i + 1) - f i) :=
    abs_of_nonpos (sub_nonpos.mpr (neg (Nat.le_succ i)))
  simp_rw [step]
  rw [Finset.sum_neg_distrib,Finset.sum_range_sub,
    abs_of_nonpos (sub_nonpos.mpr (neg (Nat.zero_le N)))]

/-- Apply at either wall, or at the dividing column. -/
theorem total_edge (ord : Monotone c ∨ Antitone c) (A H t : ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, edge G A H (c i) (c (i + 1)) t) =
      2 * (A * (height G (c 0) (c N) t + N * (4 * H))) := by
  unfold edge
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,total_height ord,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul]

/-- Conditions on the scales alone. The grid is independent of the
selected subsequence of the mesh. C is the timing error, V the speed
used in the local flight test and Δ the spacing at the cut. -/
structure Size (L A H W R C V Δ span : ℝ) (k : ℕ) : Prop where
  positive : 0 < W
  long : 2 * W ≤ L
  speed : 0 ≤ A
  tall : 1 ≤ H
  pad : A * (2 * W) ≤ H
  distance : 2 ≤ Δ / 4
  apart : 2 * H < k * (Δ / 4)
  near : Δ ≤ R
  cost : 2 * C + 2 * V ^ 2 * (Δ + 2 * C) ≤ Δ / 2
  room : 4 * (A * (span + 2 * (A * L) + 2 * H)) + 3 ≤ W

end CoverGrid

end SquarePacking.WastedSpace.SharpWaste.Gap
