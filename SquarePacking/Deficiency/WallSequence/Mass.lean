module

public import SquarePacking.Deficiency.Rectangle.Estimates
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
    (p.height : ℝ) = c ^ (-(8 / 3 : ℝ)) * p.E * X := by
  intro X
  have pk := p.height_pos
  have eq := scale_identity p pc 1
  change _ * (p.E / p.height * 1) * X = 1 at eq
  field_simp at eq
  linarith

/-- In units of X the low-angle remainder tends to zero at every width. -/
theorem Limits.mass_bound {c : ℝ} {p : ℕ → Board c} {i : Fin 4} {l b : ℝ≥0∞}
    {h : ℕ → ℝ≥0∞} (f : Limits p i l b h) (pc : 0 < c) (A α K C κ : ℝ) :
    Tendsto (fun n =>
      let q := p n
      let E := q.E
      let e := E ^ (-1 / 3 : ℝ)
      let d := e ^ 2
      let R := E / e
      let X := E / d
      (A * (E ^ 2 * (Real.sqrt (3 * α) * e) + E + Real.sqrt q.height) +
        (K * d) ^ 2 * (C * κ * R * X)) / X)
      atTop (𝓝 (A * Real.sqrt (3 * α) + K ^ 2 * C * κ)) := by
  simpa only [Board.scale, Function.comp_def] using
    (Rectangle.vertical_energy_limit pc A α K C κ).comp f.board_limit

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
