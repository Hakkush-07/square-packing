module

public import SquarePacking.WastedSpace.SharpWaste.Gap.GrowthTime
public import SquarePacking.WastedSpace.SharpWaste.Gap.StartRoom
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Selecting regular expansions without counting missing blocks twice -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {p q S η y B τ a : ℝ}
variable {side : Bool} {l u t short E v e b allowance : ℝ} {g stride d : ℕ}
    {ok : ℝ → Prop}
    (Msh : BandMesh f R false side p q y l u B (η * x ^ 24) (τ * x ^ 12) t
      short S η E g stride (stride * d) v e (a / x ^ 12) b allowance ok)

open CoverGrid

namespace BandMesh

private theorem retained_time {U N W J H B : ℝ}
    (pu : 0 < U) (ps : 0 < S) (pb : 0 < b) (sb : b ≤ 1)
    (small : 8192 * (S + 1) * b ≤ S) (large : 1 ≤ S * U)
    (time : S * U - b ^ 3 * (S * U) ≤ b * W)
    (budget : W ≤ N + (J + (H + (B + 1))))
    (jumps : J ≤ 10 * (S * U)) (brief : b * H ≤ (4 * S + 6) * b * U)
    (bad : b * B ≤ (2048 * S + 512) * b ^ 2 * U) :
    S * U / 2 ≤ b * N := by
  have cubic := mul_le_mul_of_nonneg_right
    (pow_le_of_le_one pb.le sb (by decide : 3 ≠ 0)) (by positivity : 0 ≤ S * U)
  have quad := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one pb.le sb (by decide : 2 ≠ 0)) (by positivity : 0 ≤ 2048 * S + 512)) pu.le
  linarith only [cubic,quad,time,mul_le_mul_of_nonneg_left budget pb.le,
    mul_le_mul_of_nonneg_left jumps pb.le,brief,bad,mul_le_mul_of_nonneg_right small pu.le,
    mul_le_mul_of_nonneg_left large pb.le,show 0 ≤ S * b * U by positivity,
    show 0 ≤ b * U by positivity]

/-- At least half the reference time survives all block-level tests.
The upper bound on the count also controls the price of per-block margins. -/
theorem regular_blocks {w : ℝ} (pair : TransversePair (f true).flow (f false).flow)
    (px : 0 < x) (pa : 0 < a) (ps : 0 < S) (pp : 0 < p)
    (tilt : p * x ^ 6 ≤ 2 * √(2 * a)) (pb : 0 < b) (sb : b ≤ 1 / 128)
    (pg : 0 < g) (pk : 0 < stride) (pd : 0 < d) (len : b = g / (d : ℝ))
    (fine : 1 / (d : ℝ) ≤ b ^ 3)
    (flow : g * (∫⁻ t, lineFlux (returnVelocity P δ) t) ≤ ENNReal.ofReal (b ^ 3 * x ^ 24))
    (duration : t = 2 * b) (shorter : short ≤ b) (span : u - l ≤ (S + 1) * x ^ 24)
    (step : |stride * v| = x ^ 12 / (d * a))
    (time : τ ∈ Icc 0 (b ^ 3 / a)) (window : w ≤ 2 * b ^ 2 * x ^ 12 / a)
    (small : 8192 * (S + 1) * b ≤ S) (large : 1 ≤ S * (a * x ^ 12)) :
    ∃ I : Finset ℕ, I ⊆ Msh.nodes.wholeStarts ∧ I ⊆ Msh.growth ∧
      (∀ i ∈ I, i + g ≠ Msh.nodes.m) ∧
      (∀ i ∈ I, ENNReal.ofReal w ≤ volume ((Msh.intervals i).run side)) ∧
      (∀ i ∈ I, Msh.blockError i ≤ ENNReal.ofReal (b ^ 2 / 128)) ∧
      S * (a * x ^ 12) / 2 ≤ b * I.card ∧ b * I.card ≤ 2 * (S * (a * x ^ 12)) := by
  classical
  let W := Msh.nodes.wholeStarts
  let J := W \ Msh.growth
  let H := W.filter fun i => Msh.nodes.node i / g ∈ Msh.brief
  let D := W.filter fun i => ENNReal.ofReal (b ^ 2 / 128) < Msh.blockError i
  let X := J ∪ (H ∪ (D ∪ {Msh.nodes.m - g}))
  let I := W \ X
  have sub : I ⊆ W := Finset.sdiff_subset
  have facts (i) (hi : i ∈ I) : i ∈ Msh.growth ∧ Msh.nodes.node i / g ∉ Msh.brief ∧
      Msh.blockError i ≤ ENNReal.ofReal (b ^ 2 / 128) ∧ i ≠ Msh.nodes.m - g := by
    have mem := sub hi
    simpa [X,J,H,D,mem,not_or,and_assoc,and_comm,and_left_comm] using (Finset.mem_sdiff.mp hi).2
  refine ⟨I,sub,fun i hi => (facts i hi).1,?_,?_,fun i hi => (facts i hi).2.2.1,?_⟩
  · intro i hi
    have := (facts i hi).2.2.2
    omega
  · exact fun i hi => Msh.start_room px pa pp tilt pb sb time window duration (sub hi)
      (facts i hi).2.1
  have budget : W.card ≤ I.card + (J.card + (H.card + (D.card + 1))) := by
    have cover : W ⊆ I ∪ X := by
      intro i hi
      by_cases h : i ∈ X
      · exact Finset.mem_union_right _ h
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,h⟩)
    apply ((Finset.card_le_card cover).trans (Finset.card_union_le _ _)).trans
    apply Nat.add_le_add_left
    apply (Finset.card_union_le _ _).trans
    apply Nat.add_le_add_left
    apply (Finset.card_union_le _ _).trans
    apply Nat.add_le_add_left
    simpa using Finset.card_union_le D {Msh.nodes.m - g}
  have one : b ≤ 1 := by linarith
  have half : 1 / (d : ℝ) ≤ 1 / 2 :=
    (fine.trans (pow_le_of_le_one pb.le one (by decide : 3 ≠ 0))).trans (by linarith)
  have frac : stride / ((stride * d : ℕ) : ℝ) = 1 / d := by push_cast; field_simp
  have jumps := (Msh.mesh.estimates pb one (by positivity) (by positivity)
    (frac.trans_le half) (frac.trans_le fine)).2.1
  have net := Msh.whole_time pk pd pg len
  have target : a / x ^ 12 * (S * x ^ 24) = S * (a * x ^ 12) := by field_simp
  rw [target] at net
  refine ⟨?_,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card sub))
    pb.le).trans net.2⟩
  apply retained_time (by positivity) ps pb one small large net.1
    (J := J.card) (H := H.card) (B := D.card) (by exact_mod_cast budget)
  · exact (Nat.cast_le.mpr (Msh.nodes.whole_resets (Finset.Subset.refl W) _)).trans
      (jumps.trans_eq (congrArg (10 * ·) target))
  · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Msh.nodes.whole_brief Msh.brief))
      pb.le).trans (Msh.brief_time px pa pb duration shorter span step len)
  exact Msh.expensive_time (I := D) pair px pa ps pp tilt pb pg pk pd one fine half flow
    (Finset.filter_subset _ _) (fun _ hi => (Finset.mem_filter.mp hi).2.le)


end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
