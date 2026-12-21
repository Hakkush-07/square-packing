module

public import SquarePacking.Piercing.Fractional
import SquarePacking.Piercing.Density.Translation
import SquarePacking.HypercubePacking.LocalWaste
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! # Left continuity of the fractional piercing number

Above the diameter of a unit tile, every tile can be translated into a
slightly smaller box. Weak limits of fractional covers therefore charge
every closed neighbourhood of the original tile, even on the walls.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace SquarePacking.Piercing

open HypercubePacking

variable {d : ℕ} {L x : ℝ}

theorem fractionalNumber_mono (d : ℕ) : Monotone (fractionalNumber d) := by
  intro x y hxy
  refine le_iInf fun μ => le_iInf fun h => IsFractionalCover.bound ?_
  exact ⟨h.1, fun q hq => h.2 q (hq.trans (Icc_subset_Icc le_rfl fun _ => hxy))⟩

/-- Move towards the lower wall only along coordinates where the centre
lies in the upper half. The displacement is at most the side shortfall. -/
private theorem shift_tile {q : UnitCube d} (hq : q.closedTile ⊆ container d L)
    (lo : (L + Real.sqrt d) / 2 < x) (hi : x < L) {r : ℝ} (hr : L - x ≤ r) :
    ∃ q' : UnitCube d, q'.closedTile ⊆ container d x ∧
      q'.closedTile ⊆ Metric.cthickening r q.closedTile := by
  let v : HypercubePacking.Point d := fun i => if L / 2 < q.center i then x - L else 0
  refine ⟨q.translate v, ?_, ?_⟩
  · intro p hp
    rw [UnitCube.mem_translate_closed] at hp
    have both (i : Fin d) : 0 ≤ p i ∧ p i ≤ x := by
      have a : 0 ≤ p i - v i := (hq hp).1 i
      have b : p i - v i ≤ L := (hq hp).2 i
      have c : |p i - v i - q.center i| ≤ Real.sqrt d / 2 :=
        (PiLp.norm_apply_le (WithLp.toLp 2 (p - v - q.center)) i).trans
          (UnitCube.norm_sub_center_le hp)
      rw [abs_le] at c
      unfold v at a b c
      split_ifs at a b c <;> constructor <;> linarith
    exact ⟨fun i => (both i).1, fun i => (both i).2⟩
  · intro p hp
    rw [UnitCube.mem_translate_closed] at hp
    apply Metric.mem_cthickening_of_dist_le _ _ _ _ hp
    rw [dist_pi_le_iff (by linarith : 0 ≤ r)]
    intro i
    rw [Real.dist_eq, Pi.sub_apply, sub_sub_cancel]
    unfold v
    split <;> rw [abs_le] <;> constructor <;> linarith

/-- No mass outside the largest box is needed. -/
private theorem bounded_cover (h : x ≤ L) {C : ℝ≥0∞} (hc : C ≠ ∞)
    (lt : fractionalNumber d x < C) :
    ∃ μ : FiniteMeasure (HypercubePacking.Point d), μ.mass ≤ C.toNNReal ∧ μ (container d L)ᶜ = 0 ∧
      IsFractionalCover x (μ : Measure (HypercubePacking.Point d)) := by
  obtain ⟨ν, hν⟩ := iInf_lt_iff.mp lt
  obtain ⟨cover, cost⟩ := iInf_lt_iff.mp hν
  have total : ν.restrict (container d L) univ ≤ ν univ := Measure.restrict_le_self _
  let μ : FiniteMeasure (HypercubePacking.Point d) :=
    ⟨ν.restrict (container d L), ⟨total.trans_lt cover.1⟩⟩
  refine ⟨μ, ?_, ?_, total.trans_lt cover.1, ?_⟩
  · exact ENNReal.toNNReal_mono hc (total.trans cost.le)
  · have closed : IsClosed (container d L) := isClosed_Icc
    change (ν.restrict (container d L) (container d L)ᶜ).toNNReal = 0
    rw [Measure.restrict_apply closed.measurableSet.compl]
    simp
  · intro q hq
    change 1 ≤ ν.restrict (container d L) q.closedTile
    have sub : q.closedTile ⊆ container d L := hq.trans (Icc_subset_Icc le_rfl (fun _ => h))
    rw [Measure.restrict_apply q.isClosed_closedTile.measurableSet,
      inter_eq_self_of_subset_left sub]
    exact cover.2 q hq

private theorem near_left (h : x < L) : ∀ᶠ y in 𝓝[<] L, x < y :=
  (eventually_gt_nhds h).filter_mono nhdsWithin_le_nhds

private theorem cluster_cover (big : Real.sqrt d < L)
    (ν : ℝ → FiniteMeasure (HypercubePacking.Point d))
    (covers : ∀ x < L, IsFractionalCover x (ν x : Measure (HypercubePacking.Point d)))
    {μ : FiniteMeasure (HypercubePacking.Point d)} (lim : MapClusterPt μ (𝓝[<] L) ν) :
    IsFractionalCover L (μ : Measure (HypercubePacking.Point d)) := by
  let F := 𝓝 μ ⊓ map ν (𝓝[<] L)
  have : F.NeBot := lim
  have conv : Tendsto id F (𝓝 μ) := tendsto_id.mono_left inf_le_left
  refine ⟨measure_lt_top _ _, fun q hq => ?_⟩
  have shrink := tendsto_measure_cthickening_of_isClosed
    (μ := (μ : Measure (HypercubePacking.Point d)))
    ⟨1, zero_lt_one, measure_ne_top _ _⟩ q.isClosed_closedTile
  apply ge_of_tendsto (shrink.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  apply le_trans _ (FiniteMeasure.limsup_measure_closed_le_of_tendsto conv
    (Metric.isClosed_cthickening (δ := r) (E := q.closedTile)))
  refine le_limsup_of_frequently_le ?_
  apply Eventually.frequently
  apply Eventually.filter_mono (show F ≤ map ν (𝓝[<] L) from inf_le_right)
  rw [eventually_map]
  filter_upwards [self_mem_nhdsWithin, near_left (show (L + Real.sqrt d) / 2 < L by
    linarith), near_left (show L - r < L by linarith)] with x hx lo near
  change x < L at hx
  change L - r < x at near
  obtain ⟨q', fit, sub⟩ := shift_tile hq lo hx (show L - x ≤ r by linarith)
  exact ((covers x hx).2 q' fit).trans (measure_mono sub)

/-- For box sides larger than the unit tile diameter, the fractional
piercing number has no jump from the left. -/
theorem tendsto_fractionalNumber_left (big : Real.sqrt d < L) :
    Tendsto (fractionalNumber d) (𝓝[<] L) (𝓝 (fractionalNumber d L)) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨C, haC, hC⟩ := exists_between ha
    have hc : C ≠ ∞ := (lt_of_lt_of_le hC le_top).ne
    suffices ∃ x < L, a < fractionalNumber d x by
      obtain ⟨x, hx, low⟩ := this
      filter_upwards [near_left hx] with y hy
      exact low.trans_le (fractionalNumber_mono _ (le_of_lt hy))
    by_contra! fail
    choose! ν hν using fun x (hx : x < L) =>
      bounded_cover hx.le hc ((fail x hx).trans_lt haC)
    have box : IsCompact (container d L) := isCompact_Icc
    have compact := isCompact_setOfPred_finiteMeasure_le_of_isCompact C.toNNReal box
    have freq : ∀ᶠ x in 𝓝[<] L, (ν x).mass ≤ C.toNNReal ∧ ν x (container d L)ᶜ = 0 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact ⟨(hν x hx).1, (hν x hx).2.1⟩
    obtain ⟨μ, hm, lim⟩ := compact.exists_mapClusterPt_of_frequently (f := ν) freq.frequently
    have cov := cluster_cover big ν (fun x hx => (hν x hx).2.2) lim
    have cost : (μ : Measure (HypercubePacking.Point d)) univ ≤ C := by
      rw [← FiniteMeasure.ennreal_mass]
      exact (ENNReal.coe_le_coe.mpr hm.1).trans_eq (ENNReal.coe_toNNReal hc)
    exact hC.not_ge (cov.bound.trans cost)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (fractionalNumber_mono d (le_of_lt hx)).trans_lt hb

end SquarePacking.Piercing
