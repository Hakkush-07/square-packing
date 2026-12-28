module

public import SquarePacking.WastedSpace.SharpWaste.Charging.SharedTile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Retaining one slab per cluster

A bounded set of heights admits a finite net. Keep the
leftmost net point in each cluster, so the argument never
requires the seed set to be finite or closed.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {S : Finset ℝ} {T : Set ℝ} {B : ℝ}

def slab (c : ℝ) := Icc (c - 1 / 8) (c + 1 / 8)

def outside (S : Finset ℝ) (x : ℝ) := ∀ c ∈ S, 1 / 8 ≤ |x - c|

structure Slabs (T : Set ℝ) (B : ℝ) (S : Finset ℝ) : Prop where
  small : B ≤ 1 / 20
  seeds : ∀ c ∈ S, c ∈ T
  separated : ∀ c ∈ S, ∀ d ∈ S, c ≠ d → 1 / 3 ≤ |c - d|
  cover : ∀ t ∈ T, ∃ c ∈ S, |t - c| ≤ 2 * B

theorem choose_slabs (compact : TotallyBounded T) (small : B ≤ 1 / 20)
    (cluster : ∀ t ∈ T, ∀ u ∈ T, |t - u| < 1 / 3 → |t - u| ≤ 2 * B) :
    ∃ S, Slabs T B S := by
  classical
  obtain ⟨V, sub, fin, net⟩ := Metric.finite_approx_of_totallyBounded compact
    (1 / 3 : ℝ) (by norm_num)
  let S := fin.toFinset.filter fun c => ∀ d ∈ V, |c - d| < 1 / 3 → c ≤ d
  have mem (c : ℝ) : c ∈ S ↔ c ∈ V ∧ ∀ d ∈ V, |c - d| < 1 / 3 → c ≤ d := by simp [S]
  refine ⟨S, small, fun c hc => sub ((mem c).mp hc).1, ?_, ?_⟩
  · intro c hc d hd ne
    obtain ⟨cV, mc⟩ := (mem c).mp hc
    obtain ⟨dV, md⟩ := (mem d).mp hd
    by_contra! close
    exact ne (le_antisymm (mc d dV close) (md c cV (by rwa [abs_sub_comm])))
  intro t ht
  let U := {c ∈ V | |t - c| < 1 / 3}
  have f : U.Finite := fin.subset (fun _ h => h.1)
  obtain ⟨d, hd, near⟩ := mem_iUnion₂.mp (net ht)
  rw [Metric.mem_ball, Real.dist_eq] at near
  obtain ⟨c, hc, lowest⟩ := Set.exists_min_image U id f ⟨d, hd, near⟩
  have tc := cluster t ht c (sub hc.1) hc.2
  refine ⟨c, (mem c).mpr ⟨hc.1, ?_⟩, tc⟩
  intro u hu near'
  have cu := cluster c (sub hc.1) u (sub hu) near'
  exact lowest u ⟨hu, abs_lt.mpr (by constructor <;> linarith [abs_le.mp tc, abs_le.mp cu])⟩

theorem Slabs.disjoint (D : Slabs T B S) {c d : ℝ} (hc : c ∈ S) (hd : d ∈ S) (ne : c ≠ d) :
    Disjoint (slab c) (slab d) := by
  rw [disjoint_left]
  intro x hx hy
  exact (D.separated _ hc _ hd ne).not_gt
    (abs_lt.mpr (by constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]))

/-- The entire radius-1/50 neighborhood of every seed is omitted
from the smooth part, even when the seed itself was discarded. -/
theorem Slabs.excluded (D : Slabs T B S) {x t : ℝ} (out : outside S x) (ht : t ∈ T) :
    1 / 50 < |x - t| := by
  obtain ⟨c, hc, near⟩ := D.cover t ht
  linarith only [out c hc, abs_sub_le x t c, near, D.small]

end SquarePacking.WastedSpace.SharpWaste.Charging
