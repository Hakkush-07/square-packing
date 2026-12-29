module

public import SquarePacking.Deficiency.WallSequence.Payment
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Normalizing cell losses in units of X -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WastedSpace.SharpWaste
open Filter Spans Charging PhysicalWindows WallAllocation
open WallEndpoints (left right)

theorem units {E : ℝ} (pe : 0 < E) :
    let e := E ^ (-1 / 3 : ℝ)
    let d := e ^ 2
    let X := E / d
    let R := E / e
    R = e * X ∧ E ^ 2 * e = X ∧ d ^ 2 * R = 1 := by
  intro e d X R
  have ep : 0 < e := Real.rpow_pos_of_pos pe _
  have eq : e ^ 3 = E⁻¹ := by
    unfold e
    rw [← Real.rpow_mul_natCast pe.le, show (-1 / 3 : ℝ) * ↑(3 : ℕ) = -1 by norm_num,
      Real.rpow_neg_one]
  refine ⟨?_, ?_, exact_scale pe⟩
  · change E / e = e * (E / e ^ 2)
    field_simp
  · change E ^ 2 * e = E / e ^ 2
    field_simp
    rw [eq]
    field_simp

theorem side {c : ℝ} (p : Board c) (pc : 0 < c) :
    let X := p.E / (p.E ^ (-1 / 3 : ℝ)) ^ 2
    (p.k : ℝ) = c ^ (-(8 / 3 : ℝ)) * p.E * X := by
  intro X
  have pk : 0 < (p.k : ℝ) := by
    obtain ⟨a, pa, ak, _⟩ := p.strict
    exact pa.trans ak
  have eq := scale_identity p pc 1
  change _ * (p.E / p.k * 1) * X = 1 at eq
  field_simp at eq
  linarith

/-- In units of X the two ends and the tile-count error are both O(e).
This estimate needs only the area bound on the number of tiles. -/
theorem mass_bound {c : ℝ} (p : Board c) (pc : 0 < c) (A α K C κ : ℝ) :
    let E := p.E
    let e := E ^ (-1 / 3 : ℝ)
    let d := e ^ 2
    let X := E / d
    let R := E / e
    let Y := c ^ (-(8 / 3 : ℝ))
    16 * p.n / E ^ 4 + A * E ^ 2 * (Real.sqrt (3 * α) * e) +
      (K * d) ^ 2 * (C * κ * R * X + 10 * p.k) ≤
    (A * Real.sqrt (3 * α) + K ^ 2 * C * κ + (16 * Y ^ 2 + 10 * K ^ 2 * Y) * e) * X := by
  intro E e d X R Y
  have pe : 0 < E := p.positive
  have ep : 0 < e := Real.rpow_pos_of_pos pe _
  have pr : 0 < R := div_pos pe ep
  obtain ⟨rx, ex, dr⟩ := units pe
  change R = e * X at rx
  change E ^ 2 * e = X at ex
  change d ^ 2 * R = 1 at dr
  have k : (p.k : ℝ) = Y * E * X := side p pc
  have nn : (p.n : ℝ) ≤ (p.k : ℝ) ^ 2 := by
    simpa only [Fintype.card_fin, sq] using
      p.P.card_le_area (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have first : 16 * p.n / E ^ 4 ≤ 16 * Y ^ 2 * e * X := by
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left nn (by norm_num : (0 : ℝ) ≤ 16))
      (by positivity : 0 ≤ E ^ 4)).trans_eq
    rw [k, ← ex]
    field_simp
  have last : (K * d) ^ 2 * (C * κ * R * X + 10 * p.k) =
      (K ^ 2 * C * κ + 10 * K ^ 2 * Y * e) * X := by
    have ed : d ^ 2 * E = e := by
      have rel : R * e = E := div_mul_cancel₀ _ ep.ne'
      calc
        _ = d ^ 2 * (R * e) := by rw [rel]
        _ = e := by rw [← mul_assoc, dr, one_mul]
    rw [k]
    linear_combination K ^ 2 * C * κ * X * dr + 10 * K ^ 2 * Y * X * ed
  rw [last, show A * E ^ 2 * (Real.sqrt (3 * α) * e) = A * Real.sqrt (3 * α) * X by
      rw [← ex]; ring]
  exact (add_le_add (add_le_add first le_rfl) le_rfl).trans_eq (by ring)

/-- A sufficiently small tolerance for the elementary power conditions
exists for every fixed choice of constants. -/
theorem admissible {α κ : ℝ} (pa : 0 < α) (pk : 0 < κ) (C K : ℝ) :
    ∀ᶠ E : ℝ in atTop,
      let e := E ^ (-1 / 3 : ℝ)
      let δ := E ^ (-1 / 12 : ℝ)
      1 ≤ E ∧ 0 < e ∧ e ≤ 1 ∧ 1 ≤ E * (α * e) ∧ e ≤ δ / 2 ∧ δ ≤ slopeCutoffAngle ∧
      C * e ≤ κ ∧ 1 ≤ κ * (E * e) ∧ (K + α) * e ^ 2 ≤ δ / 2 ∧ (K + α) ^ 2 * e ^ 2 ≤ α := by
  have small : Tendsto (fun E : ℝ => E ^ (-1 / 3 : ℝ)) atTop (𝓝 0) := by
    rw [neg_div]
    exact tendsto_rpow_neg_atTop (by norm_num)
  have scales := WallEndpoints.label_scales zero_lt_one (K + α) 1
  have big := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)
  have tiny := (small.pow 2).const_mul ((K + α) ^ 2)
  have enough := small.const_mul C
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0)] at tiny enough
  filter_upwards [scales, big.eventually (eventually_ge_atTop (1 / α)),
    big.eventually (eventually_ge_atTop (1 / κ)), tiny.eventually (ge_mem_nhds pa),
    enough.eventually (ge_mem_nhds pk), WallEndpoints.label_scales zero_lt_one 1 1]
    with E sizes bigA bigK tiny enough unit
  intro e δ
  obtain ⟨large, hd, cut, _, _, _, _, _, pos, le, cap, _⟩ := sizes
  have pe := zero_lt_one.trans_le large
  have eq : E ^ (2 / 3 : ℝ) = E * e := by
    rw [mul_comm]
    change _ = E ^ (-1 / 3 : ℝ) * E
    rw [← Real.rpow_add_one pe.ne']
    norm_num
  rw [eq, div_le_iff₀ pa] at bigA
  rw [eq, div_le_iff₀ pk] at bigK
  obtain ⟨_, _, _, _, _, _, _, _, _, _, one, _⟩ := unit
  refine ⟨large, pos, le, by linarith, by simpa only [one_mul] using one, cut,
    enough, by linarith, ?_, tiny⟩
  change (K + α) * e ≤ δ / 2 at cap
  rw [sq, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right cap pos.le).trans (mul_le_of_le_one_right
    (half_pos hd).le le)

end SquarePacking.Deficiency.WallSequence
