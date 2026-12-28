module

public import SquarePacking.WastedSpace.SharpWaste.Gap.FrontGrowth
public import SquarePacking.WastedSpace.SharpWaste.Gap.GridBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # New width and separated entries on the measured mesh -/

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

/-- A growth block with small total error gains physical width of order
the block length. This is the actual set difference in initial coordinates. -/
theorem fresh_width (pair : TransversePair (f true).flow (f false).flow)
    (px : 0 < x) (pa : 0 < a) (pp : 0 < p) (small : p ≤ π)
    (tilt : p * x ^ 6 ≤ 2 * √(2 * a)) (pk : 0 < stride) (pd : 0 < d)
    (len : b = g / (d : ℝ)) (pb : 0 < b) (sb : b ≤ 1)
    (flux : (∫⁻ t, lineFlux (returnVelocity P δ) t) ≠ ∞)
    {i : ℕ} (hi : i ∈ Msh.nodes.wholeStarts) (growth : i ∈ Msh.growth)
    (cheap : Msh.blockError i ≤ ENNReal.ofReal (b ^ 2 / 128)) :
    ENNReal.ofReal (b * x ^ 12 / (16 * a)) ≤ volume (Msh.blockRun i g \ Msh.blockRun i 0) := by
  have pos : 0 < 1 - cos p := by nlinarith [turn_lower pp small]
  have net := (Msh.net_growth pair pk pd len flux hi growth).trans
    (add_le_add le_rfl (mul_le_mul_right cheap _))
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr pos).ne'
    ENNReal.ofReal_ne_top).mp
  apply (ENNReal.mul_le_mul_iff_right (a := 2) (by norm_num) (by norm_num)).mp
  apply (ENNReal.add_le_add_iff_right (a := 3 * ENNReal.ofReal (b ^ 2 / 128))
    (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)).mp
  apply le_trans _ net
  rw [← ENNReal.ofReal_mul pos.le,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have rate := mul_le_mul_of_nonneg_right (high_rate px pa pp tilt)
    (by positivity : 0 ≤ b * x ^ 12 / (16 * a))
  rw [show 4 * a / x ^ 12 * (b * x ^ 12 / (16 * a)) = b / 4 by field_simp; norm_num] at rate
  nlinarith

/-- The same error bound that certifies growth pays for every withdrawal.
An initial width of one window already leaves a surviving point. -/
theorem mesh_delay (pair : TransversePair (f true).flow (f false).flow)
    (px : 0 < x) (pa : 0 < a) (pp : 0 < p) (small : p ≤ π)
    (tilt : √(2 * a) / 2 ≤ p * x ^ 6) (pk : 0 < stride) (pd : 0 < d)
    (pb : 0 < b) (sb : b ≤ 1 / 128) (fine : 1 / (d : ℝ) ≤ b ^ 3)
    (flux : (∫⁻ t, lineFlux (returnVelocity P δ) t) ≠ ∞)
    {i : ℕ} (hi : i ∈ Msh.nodes.wholeStarts) (growth : i ∈ Msh.growth)
    (cheap : Msh.blockError i ≤ ENNReal.ofReal (b ^ 2 / 128))
    {z w : ℝ} (wide : b ^ 2 * x ^ 12 / a ≤ w)
    (room : ENNReal.ofReal w ≤ volume ((Msh.intervals i).run side))
    (start : z ∈ Msh.anchors i w) (inside : Icc z (z + w) ⊆ Msh.blockRun i g) :
    separatedEntries (Msh.blockRun i) g d b w z := by
  have nk := sub_nonneg.mpr (cos_le_one p)
  have pw := lt_of_lt_of_le (by positivity) wide
  have raw : a ≤ 16 * (1 - cos p) * x ^ 12 := by
    linarith only [pow_le_pow_left₀ (by positivity) tilt 2,
      sq_sqrt (by positivity : 0 ≤ 2 * a),
      mul_le_mul_of_nonneg_right (turn_lower pp small) (pow_nonneg px.le 12)]
  have width : b ^ 2 / 32 ≤ (1 - cos p) * (w / 2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right wide
      (by norm_num : (0 : ℝ) ≤ 2)) nk)
    field_simp
    linarith only [raw]
  have loss : Msh.withdrawals i < volume (Msh.blockRun i 0) := by
    rw [Msh.initial_run pair]
    apply lt_of_not_ge
    intro h
    have cost := (mul_le_mul_right (room.trans h) _).trans
      ((Msh.paid_withdrawals pair hi growth).trans cheap)
    rw [← ENNReal.ofReal_mul nk,ENNReal.ofReal_le_ofReal_iff (by positivity)] at cost
    nlinarith
  have tick : 1 / (d : ℝ) ≤ b ^ 2 / 128 := fine.trans
    (by linarith only [mul_le_mul_of_nonneg_right sb (sq_nonneg b)])
  apply front_delay (Msh.blockRun i) (by positivity) nk pw tick width
    (fun _ _ => (Msh.intervals _).pull_interval pair _ _ _) loss
    (Msh.block_speed pair pk pd flux hi cheap) _ inside
  rw [Msh.initial_run pair]
  apply (clippedAnchors_off start).2.mono_right
  cases side
  · exact subset_union_left
  exact subset_union_right


end BandMesh

end SquarePacking.WastedSpace.SharpWaste.Gap
