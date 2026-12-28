module

public import SquarePacking.WastedSpace.SharpWaste.Spans.EndCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Discarding the overshoots before the section choice

A single exceptional set in the transverse family works for every
cell, every height and both signs. Each exceptional time costs at
least half the threshold times the nominal width.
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
variable {R : ↥f.grid → Work} {μ : ℝ}

theorem grid_time (start : s ≤ -5) (stop : L + 5 ≤ r)
    (adj : ∀ i, Adjusted (f.large i) (R i)) (i : ↥f.grid) :
    Icc 0 L ⊆ Icc (R i).first (R i).last := by
  have l := (adj i).1.2
  have h := (adj i).2.1
  rw [(f.retained.tube i).start] at l
  rw [(f.retained.tube i).stop] at h
  exact Icc_subset_Icc (by linarith) (by linarith)

theorem end_cap (hl : 0 ≤ L) (hp : 0 < δ) (pw : 0 < W) (pm : 0 < μ)
    (source : GridSource f) (start : s ≤ -5) (stop : L + 5 ≤ r)
    (adj : ∀ i, Adjusted (f.large i) (R i))
    {η κ : ℝ} (ready : ∀ i, ∃ B H, (f.large i).Ready (R i) ρ η κ B H)
    {B : ℝ} (bound : movingError W f.large R (magnitude P.pinwheelCompletion δ d)
      f.flow.position ≤ ENNReal.ofReal (W * (μ / 2) * B)) :
    ∃ X : Set ℝ, volume X ≤ ENNReal.ofReal B ∧
      ∀ y ∈ Icc 0 L, y ∉ X →
        (∀ z, |traceLine P.pinwheelCompletion δ (across d) y z| ≤ μ / 2) →
        ∀ i, (f.large i).clipped (R i) y ≤ μ := by
  let A := overshoot f R μ
  have time : Icc 0 L ⊆ Icc s r := Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨⋃ i, A i,?_,?_⟩
  · have pos : 0 < W * (μ / 2) := by positivity
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr pos).ne'
      ENNReal.ofReal_ne_top).mp
    apply (mul_le_mul_right (measure_iUnion_le A) _).trans
    rw [tsum_fintype,Finset.mul_sum,← ENNReal.ofReal_mul pos.le]
    apply le_trans _ bound
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨B,H,r⟩ := ready i
    exact overshoot_cost source pw (grid_time start stop adj) time i
      (overshoot_measurable hl hp i r)
  intro y hy out low i
  have le : uncut (f.large i) (R i) y ≤ μ := le_of_not_gt fun bad =>
    out (mem_iUnion.mpr ⟨i,hy,bad,low⟩)
  have data := (f.retained.tube i).scaled.toBasic
  exact max_le ((sub_le_self _ (div_nonneg data.floor data.weight.pos.le)).trans le) pm.le

theorem end_scale {T q M C : ℝ} (pq : 0 < q) (pm : 0 < M) (pc : 0 < C) :
    ∀ᶠ x : ℝ in atTop, T / x ^ 12 ≤ 1 / x ^ 7 / 2 ∧ ∀ W ≤ M * x ^ 18,
      (2 * x ^ 2 + 2) * C * ((diskArea 200).toReal * W) ≤
        x ^ 2 * (1 / x ^ 7 / 2) * (q * x ^ 30) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),(tendsto_pow_atTop (by decide : 5 ≠ 0)).eventually
    (eventually_ge_atTop (max (2*T) (8 * C * (diskArea 200).toReal * M / q)))]
    with x one big
  have px := zero_lt_one.trans_le one
  obtain ⟨lo,hi⟩ := max_le_iff.mp big
  constructor
  · field_simp
    linarith
  intro W le
  have up : 2 * x ^ 2 + 2 ≤ 4 * x ^ 2 := by nlinarith
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le ENNReal.toReal_nonneg)
    (by positivity : 0 ≤ (2 * x ^ 2 + 2) * C)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right up pc.le)
    (by positivity : 0 ≤ (diskArea 200).toReal * (M * x ^ 18))).trans
  rw [show x ^ 2 * (1 / x ^ 7 / 2) * (q * x ^ 30) = q * x ^ 25 / 2 by field_simp]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ pq).mp hi)
    (by positivity : 0 ≤ x ^ 20)]

end SquarePacking.WastedSpace.SharpWaste.Spans
