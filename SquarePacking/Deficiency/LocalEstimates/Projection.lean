module

public import SquarePacking.Deficiency.LocalEstimates.Grid
import Mathlib.Tactic.Linarith

/-! # Bounding the middle band left in unmarked strips

On a transverse cell meeting the band, either the whole cell lies above
half the threshold or its variation pays half the threshold. Charge the
exceptional width against those two quantities and integrate in height.
This avoids choosing a point on each nonempty section measurably.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.LocalEstimates

open SquarePacking.WastedSpace.SharpWaste
open SquarePacking.WastedSpace.SharpWaste.Spans

variable {q : Point → ℝ} {w : Point → ℝ≥0∞}
  {S : Set Point} {R L u : ℝ} {B T : ℝ≥0∞}

private theorem cell_charge (ctrl : Controlled q w) (i : ℤ) (t : ℝ)
    (size : volume {x ∈ cell R i | (x, t) ∈ S} ≤ B * ENNReal.ofReal R)
    (cost : volume {x ∈ cell R i | (x, t) ∈ S} ≤ T * ENNReal.ofReal u) :
    volume {x ∈ cell R i | (x, t) ∈ S ∧ 2 * u ≤ q (x, t)} ≤
      B * volume {x ∈ cell R i | u ≤ q (x, t)} +
      T * (∫⁻ x in cell R i, w (x, t)) := by
  by_cases high : ∃ y ∈ cell R i, 2 * u ≤ q (y, t)
  · obtain ⟨y, hy, large⟩ := high
    apply (measure_mono (show {x ∈ cell R i | (x, t) ∈ S ∧ 2 * u ≤ q (x, t)} ⊆
      {x ∈ cell R i | (x, t) ∈ S} from fun _ hx => ⟨hx.1, hx.2.1⟩)).trans
    by_cases low : ∃ x ∈ cell R i, q (x, t) < u
    · obtain ⟨x, hx, small⟩ := low
      apply le_add_left
      apply cost.trans
      apply mul_le_mul_right
      have le : u ≤ |q (y, t) - q (x, t)| :=
        le_trans (by linarith) (le_abs_self _)
      exact ((ENNReal.ofReal_le_ofReal le).trans (ctrl x y t)).trans
        (lintegral_mono_set (ordConnected_Ico.uIcc_subset hx hy))
    apply le_add_right
    have eq : {x ∈ cell R i | u ≤ q (x, t)} = cell R i :=
      Subset.antisymm (fun _ h => h.1) (fun x h => ⟨h, le_of_not_gt fun a => low ⟨x, h, a⟩⟩)
    rw [eq, cell, Real.volume_Ico, show (i + 1 : ℝ) * R - i * R = R by ring]
    exact size
  have empty : {x ∈ cell R i | (x, t) ∈ S ∧ 2 * u ≤ q (x, t)} = ∅ :=
    eq_empty_of_forall_notMem fun x hx => high ⟨x, hx.1, hx.2.2⟩
  rw [empty, measure_empty]
  exact bot_le

private theorem row_charge (ctrl : Controlled q w) (mq : Measurable q)
    (board : S ⊆ rect L L) (pr : 0 < R) (F : Finset ℤ) (t : ℝ)
    (width : ∀ i ∉ F, volume {x ∈ cell R i | (x, t) ∈ S} ≤ B * ENNReal.ofReal R ∧
      volume {x ∈ cell R i | (x, t) ∈ S} ≤ T * ENNReal.ofReal u) :
    volume {x | (x, t) ∈ S ∧ x ∉ cells R F ∧ 2 * u ≤ q (x, t)} ≤
      B * volume {x | u ≤ q (x, t)} + T * (∫⁻ x, w (x, t)) := by
  let G := Finset.Icc (0 : ℤ) ⌊L / R⌋ \ F
  let W := {x | u ≤ q (x, t)}
  have mw : MeasurableSet W := measurableSet_le measurable_const
    (mq.comp (measurable_id'.prodMk measurable_const))
  have sep : (G : Set ℤ).PairwiseDisjoint (fun i => cell R i ∩ W) := by
    rw [pairwiseDisjoint_iff]
    rintro i _ j _ ⟨x, a, b⟩
    exact ((cell_index pr).mp a.1).symm.trans ((cell_index pr).mp b.1)
  let E := fun i => {x ∈ cell R i | (x, t) ∈ S ∧ 2 * u ≤ q (x, t)}
  apply le_trans (b := volume (⋃ i ∈ G, E i)) (measure_mono ?_)
  · apply (measure_biUnion_finset_le ..).trans
    calc
      _ ≤ ∑ i ∈ G, (B * volume (cell R i ∩ W) + T * (∫⁻ x in cell R i, w (x, t))) := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨a, b⟩ := width i (Finset.mem_sdiff.mp hi).2
        exact cell_charge ctrl i t a b
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← measure_biUnion_finset sep (fun _ _ => measurableSet_Ico.inter mw),
          ← lintegral_biUnion_finset (cells_apart pr G) (fun _ _ => measurableSet_Ico)]
        exact add_le_add
          (mul_le_mul_right (measure_mono (iUnion₂_subset fun _ _ => inter_subset_right)) _)
          (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)
  rintro x ⟨hx, out, large⟩
  have mem : x ∈ cell R ⌊x / R⌋ := (cell_index pr).mpr rfl
  have b : x ∈ Icc 0 L := (board hx).1
  refine mem_iUnion₂.mpr ⟨⌊x / R⌋, Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩,
    mem, hx, large⟩
  · exact Int.floor_nonneg.mpr (div_nonneg b.1 pr.le)
  · exact Int.floor_mono (div_le_div_of_nonneg_right b.2 pr.le)
  · exact fun h => out (mem_iUnion₂.mpr ⟨_, h, mem⟩)

/-- Area charged to the enlarged band and the total transverse variation. -/
theorem strip_projection (ctrl : Controlled q w) (mq : Measurable q) (mw : Measurable w)
    (ms : MeasurableSet S) (board : S ⊆ rect L L) (pr : 0 < R) {F : Finset ℤ}
    {b c : ℝ} (width : ∀ i ∉ F, ∀ t : ℝ,
      volume {x ∈ cell R i | (x, t) ∈ S} ≤ ENNReal.ofReal b * ENNReal.ofReal R ∧
      volume {x ∈ cell R i | (x, t) ∈ S} ≤ ENNReal.ofReal c * ENNReal.ofReal u) :
    volume {p ∈ S | p.1 ∉ cells R F ∧ 2 * u ≤ q p} ≤
      ENNReal.ofReal b * volume {p | u ≤ q p} + ENNReal.ofReal c * (∫⁻ p, w p) := by
  have low := measurableSet_le (measurable_const (a := u)) mq
  have high : MeasurableSet {p ∈ S | p.1 ∉ cells R F ∧ 2 * u ≤ q p} :=
    ms.inter ((measurable_fst (cells_measurable R F)).compl.inter
      (measurableSet_le measurable_const mq))
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm high, Measure.prod_apply_symm low,
    lintegral_prod_symm _ mw.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (f := fun t : ℝ => ENNReal.ofReal b *
      volume ((fun x => (x, t)) ⁻¹' {p | u ≤ q p}))
      (measurable_const.mul (measurable_measure_prodMk_right low))]
  exact lintegral_mono fun t => row_charge ctrl mq board pr F t (fun i hi => width i hi t)

end SquarePacking.Deficiency.LocalEstimates
