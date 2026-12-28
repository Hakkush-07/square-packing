module

public import SquarePacking.WastedSpace.SharpWaste.Spans.PhaseJump
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # On a retained path the source is the secant of the magnitude

The small swept budget keeps the whole long tube on the real
branch. The bound holds on the closed strip and at both ends.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging Filter

variable {n : ℕ} {L s r δ W M e α β U N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {d : TransportDirection}
    {f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z}
    {x p y a b T η ε σ H B : ℝ} {u g w cost : ℝ → ℝ} {S G : Set ℝ}

def GridSource (f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z) :=
  ∀ y z, OnGrid f y z → ∀ t ∈ Icc s r,
    let pt := (move f.flow y t z,t)
    magnitude P.pinwheelCompletion δ d pt =
      |signedField P.pinwheelCompletion δ (d.physical pt)|

theorem grid_source {K D : ℝ} (pk : 0 < K) (pd : 0 < D) :
    ∀ᶠ x : ℝ in atTop, ∀ {n : ℕ} {L δ : ℝ} {P : Packing (Fin n) L L},
    0 ≤ L → 1 / x ^ 2 ≤ δ → δ ≤ Real.pi / 8 →
    ∀ {d : TransportDirection} {s r W M e α U N k J A ρ ξ h γ Z : ℝ}
      (f : Family P d s r δ W M e α (1 / x ^ 3) U N k K J A ρ ξ D h γ Z), GridSource f := by
  obtain ⟨Y,py,real⟩ := real_windows
  filter_upwards [eventually_gt_atTop (D + Y)] with x big
  have px : 0 < x := by linarith
  intro n L δ P hl lo hs d s r W M e α U N k J A ρ ξ h γ Z f y z hz t ht
  have hp : 0 < δ := lt_of_lt_of_le (by positivity) lo
  have thin : (D + Y) * (1 / x ^ 3) < δ := lt_of_lt_of_le (by field_simp; linarith) lo
  obtain ⟨i,hi⟩ := hz
  have keep := f.retained.tube i
  have lt := (mul_le_mul_of_nonneg_left (grid_budget f.retained i)
    (show 0 ≤ D + Y by positivity)).trans_lt thin
  have mem : t ∈ Icc (f.large i).l (f.large i).r := by rwa [keep.start,keep.stop]
  have eq := real (P.pinwheelCompletion_disjoint hl hl) hp hs keep.scaled.toBasic pk
    keep.scaled.seedTilt lt t mem _ (grid_member f.retained hi t)
  rw [keep.axis,sectionAngle,abs_mul,show |-d.sign| = 1 by
    cases d <;> norm_num [TransportDirection.sign],one_mul] at eq
  exact eq

def pathAngle (f : Family P d s r δ W M e α β U N k K J A ρ ξ D h γ Z)
    (y z t : ℝ) := magnitude P.pinwheelCompletion δ d (move f.flow y t z,t)

theorem GridSource.source (real : GridSource f) {z t : ℝ}
    (hz : OnGrid f y z) (ht : t ∈ Icc s r) :
    windowSource P.pinwheelCompletion δ d (move f.flow y t z,t) =
      (Real.cos (pathAngle f y z t))⁻¹ - 1 := by
  rw [windowSource,pathAngle,real _ _ hz t ht,Real.cos_abs]

theorem PathData.peak (data : PathData f u cost S G x y a p σ H) {z v t : ℝ}
    (hz : z ∈ G) (hv : |v - z| = p ∨ v = z) (ht : t ∈ Icc s r) :
    pathAngle f y v t ∈ Icc 0 H := by
  have le := (data.members hz hv).1.1
  exact ⟨norm_nonneg _,(data.budget.low _ (le.trans data.low) t ht).1.trans le⟩

end SquarePacking.WastedSpace.SharpWaste.Spans
