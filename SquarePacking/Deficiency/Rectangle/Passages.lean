module

public import SquarePacking.Deficiency.OrderedCover.Limits
public import SquarePacking.Deficiency.Rectangle.RowScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Horizontal ordered covering at full height, uniformly in the width

Only the exceptional set is measured against the height. The cut and
both physical integrals use the entire width. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.Rectangle

open WastedSpace.SharpWaste StripFlow ColumnPitch StripCover

open Filter Ordered Wide

private theorem small_rows {c ε d : ℝ} (pe : 0 < ε) (F : ℝ) :
    ∀ᶠ k : ℕ in atTop, F * Tall.budget c k / d ≤ ε / 2 * k := by
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 8)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop ((F * c / d) / (ε / 2))),
    eventually_gt_atTop 0] with k bound hk
  have pk : 0 < (k : ℝ) := by exact_mod_cast hk
  have cmp := mul_le_mul_of_nonneg_right ((div_le_iff₀ (half_pos pe)).mp bound)
    (Real.rpow_nonneg pk.le (3 / 8))
  simp only [Function.comp_apply, mul_right_comm _ (ε / 2), ← Real.rpow_add pk,
    show (5 / 8 : ℝ) + 3 / 8 = 1 by norm_num, Real.rpow_one] at cmp
  unfold Tall.budget
  rw [mul_comm (ε / 2)]
  apply le_trans _ cmp
  exact le_of_eq (by ring)

theorem horizontal_passages {c ε τ : ℝ} (pc : 0 < c) (pe : 0 < ε) (pt : 0 < τ) (B K : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ {m n l : ℕ} (P : Packing (Fin m) n k) (Q : Packing (Fin l) n n),
    k ≤ n → SquareExtension P Q → P.StrictlyCompressed → P.waste ≤ Tall.budget c k →
      OrderedCover.PassagesOn (rowTest Q) n k (Tall.budget c k) ε τ B K := by
  obtain ⟨C, G, lc, lg, blocks⟩ := wide_blocks
  obtain ⟨p, pp, covering⟩ := Wide.block_cover
  obtain ⟨F, pf, good⟩ := good_rows
  have pos := zero_lt_one.trans_le lc
  have pg := zero_lt_one.trans_le lg
  obtain ⟨M, pm, small⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((show Tendsto (fun M => C * c ^ (8 / 3 : ℝ) / M) atTop (nhds 0) from
      tendsto_const_nhds.div_atTop tendsto_id).eventually (gt_mem_nhds (half_pos pe)))).exists
  let A := peakScale C M
  let q := squareScale C G M
  let L := B * (2 * factor A q p + 9) + 8 * K
  let d := min (1 / 200) (τ / (|L| + 1))
  have pd : 0 < d := by unfold d; positivity
  have loss : L * d ≤ τ := by
    have b := (le_div_iff₀ (by positivity : 0 < |L| + 1)).mp
      (show d ≤ τ / (|L| + 1) from min_le_right ..)
    linarith only [b, mul_le_mul_of_nonneg_right (le_abs_self L) pd.le, pd]
  have grow := Tall.growth pc
  filter_upwards [grow.eventually (Tall.ready C G M pm), grow.eventually
    (fit pos pg pm pd (min_le_left ..) pp), grow.eventually (cap_fit A),
    grow.eventually (eventually_gt_atTop 0), (Tall.exceptional_limit pc C pm).eventually
      (ge_mem_nhds small), small_rows (c := c) (d := d) pe F, eventually_gt_atTop 0]
    with k ready fits caps ep ex extra hk
  intro m n l P Q le ext strict waste
  have w := ext.waste.trans_le waste
  obtain ⟨U, mu, su, _, use⟩ := blocks Q le w ready
  obtain ⟨V, mv, sv, row⟩ := good Q pd
  have pk : 0 < (k : ℝ) := by exact_mod_cast hk
  refine ⟨U ∪ V, mu.union mv, ?_, ?_⟩
  · apply (measure_union_le ..).trans
    have a := su.trans (ENNReal.ofReal_le_ofReal ((div_le_iff₀ pk).mp ex))
    have b := sv.trans (ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left w pf.le) pd.le).trans extra))
    apply (add_le_add a b).trans_eq
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  intro y hy out
  obtain ⟨δ, sd, cap, order⟩ := caps
  have mem : y ∈ rows ⌊y⌋₊ (Tall.height (Tall.budget c k)) :=
    ⟨Nat.floor_le hy.1, by linarith only [Nat.lt_floor_add_one y, ready.height]⟩
  obtain ⟨b⟩ := use _ ⟨y, mem, hy, fun h => out (Or.inl h)⟩
  obtain ⟨j, hj, split⟩ := covering b fits ep le w (short_on_strip b ext strict)
  obtain ⟨D, bound⟩ := row y (fun h => out (Or.inr h))
  exact ⟨j, hj, fun _ hf => (sub_le_sub_left loss _).trans
    (split y mem D bound δ sd cap order hf)⟩

end SquarePacking.Deficiency.Rectangle
