module

public import SquarePacking.SquareCovering.Sharp.StripCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An integrated comparison field with the loss at the high endpoint only -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s r U e N T α K C : ℝ}
    {F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s}
    {Y : Batch e N} {S I : Finset Life} {σ : ↥I → ℝ} {P : ↥I → WindowProfile}
variable {V : ℝ → ℝ → ℝ} {ξ : Point → ℝ≥0∞} {J τ : ℝ} {area : ℝ≥0∞}

structure FieldEstimate (t : Fin n → UnitSquare) (L δ α e K τ : ℝ) (V : ℝ → ℝ → ℝ)
    (ξ : Point → ℝ≥0∞) (area : ℝ≥0∞) : Prop where
  measurable : Measurable ξ
  total : (∫⁻ z, ξ z) ≤ area
  upper : ∀ z : Point, ENNReal.ofReal (V z.2 z.1 - ‖vector t L δ z‖) ≤ ξ z
  lower : ∀ z ∈ Icc 0 L ×ˢ Icc 0 L, horizontalFlat (complete t L) 10 e α z →
    ‖vector t L δ z‖ ∈ Icc (3 * α * e) K →
    ENNReal.ofReal (‖vector t L δ z‖ - V z.2 z.1) ≤ ξ z + ENNReal.ofReal τ

theorem Selected.field_estimate (sel : Selected F S I σ U α e T)
    (schedule : CoverSchedule F r U Y S) (fit : OnLife F P)
    (pieces : Pieces Finset.univ (ribbons F σ P (2 * T * e)) (tasks P) .vertical (2 * T * e))
    (hp : 0 < δ) (pu : 0 < U) (pe : 0 < e) (nt : 0 ≤ T) (nc : 0 ≤ C)
    (floor : ∀ i, (2 * α + 2 * J) * e + (P i).floor / (P i).M ≤ τ)
    {price : ℝ} (sum : (∑ i, 3 * U * ∫ v in Icc (P i).work.first (P i).work.last,
      shortError F σ P C i v) ≤ price)
    (bounds : ∀ i, ∀ z : Point, touches F i.val z →
      shortValue F σ P (2 * T * e) i z.2 ≤ ‖vector t L δ z‖ + shortError F σ P C i z.2 ∧
      (Eligible t L δ (3 * U) α e T z →
        ‖vector t L δ z‖ ≤ shortValue F σ P (2 * T * e) i z.2 + shortError F σ P C i z.2 +
          ((2 * α + 2 * J) * e + (P i).floor / (P i).M)))
    {X : Set Point} (mx : MeasurableSet X)
    (survive : ∀ z ∈ Icc 0 L ×ˢ Icc 0 L, z ∉ X → horizontalFlat (complete t L) 10 e α z →
      ‖vector t L δ z‖ ∈ Icc (3 * α * e) (T * e) →
      Eligible t L δ (3 * U) α e T z ∧ ∃ i : ↥I, touches F i.val z ∧
        z.2 ∈ Ioo (P i).work.first (P i).work.last) :
    ∃ ξ, FieldEstimate t L δ α e (T * e) τ (shortField F σ P (2 * T * e)) ξ
      (ENNReal.ofReal price + ENNReal.ofReal (T * e) * volume X) := by
  let k := 2 * T * e
  let R := ribbons F σ P k
  let U' := tasks P
  let V := shortField F σ P k
  let err := stripCost F σ P k C
  have h := sel.strip_cost schedule fit hp pu nc k
  have m (i) : Measurable (err i) := (h i).1
  have me : Measurable (fun z => ∑ i, err i z) :=
    Finset.measurable_fun_sum _ (fun i _ => m i)
  have size : (∫⁻ z, ∑ i, err i z) ≤ ENNReal.ofReal price := by
    rw [lintegral_finsetSum _ (fun i _ => m i)]
    apply le_trans _ (ENNReal.ofReal_le_ofReal sum)
    have pos (i) : 0 ≤ 3 * U * ∫ v in Icc (P i).work.first (P i).work.last,
        shortError F σ P C i v :=
      mul_nonneg (by positivity) (integral_nonneg fun _ => WindowProfile.error_pos nc)
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => pos i)]
    exact Finset.sum_le_sum fun i _ => (h i).2
  obtain ⟨N, mn, null, open'⟩ := open_ribbons F σ P k
  let extra := (X ∪ N).indicator (fun _ => ENNReal.ofReal (T * e))
  let ξ := fun z => (∑ i, err i z) + extra z
  have missed : (∫⁻ z, extra z) ≤ ENNReal.ofReal (T * e) * volume X := by
    unfold extra
    rw [lintegral_indicator (mx.union mn), setLIntegral_const]
    exact mul_le_mul_right ((measure_union_le ..).trans_eq (by rw [null, add_zero])) _
  have at_strip (i : ↥I) {z : Point} (ht : z.2 ∈ Icc (U' i).first (U' i).last)
      (hx : z.1 ∈ strip (R i) z.2) :
      touches F i.val z ∧ V z.2 z.1 = shortValue F σ P k i z.2 ∧
      ENNReal.ofReal (shortError F σ P C i z.2) ≤ ξ z := by
    refine ⟨⟨(fit i).sub ht, hx.1.le, hx.2.le⟩,
      pieces.value_eq (Finset.mem_univ i) ht hx, ?_⟩
    have le := Finset.single_le_sum (f := fun j => err j z) (fun j _ => zero_le)
      (Finset.mem_univ i)
    have eq : err i z = ENNReal.ofReal (shortError F σ P C i z.2) := by
      unfold err stripCost
      unfold U' tasks at ht
      unfold R at hx
      rw [indicator_of_mem ht, indicator_of_mem hx]
    exact eq.symm.le.trans (le.trans (le_add_right le_rfl))
  refine ⟨ξ, me.add (measurable_const.indicator (mx.union mn)), ?_, ?_, ?_⟩
  · unfold ξ
    rw [lintegral_add_left me]
    exact add_le_add size missed
  · intro z
    by_cases hz : V z.2 z.1 = 0
    · change ENNReal.ofReal (V z.2 z.1 - _) ≤ _
      rw [hz, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (norm_nonneg _))]
      exact zero_le
    obtain ⟨i, _, ht, hx⟩ := active_strip (z := z) hz
    obtain ⟨touch, eq, le⟩ := at_strip i ht hx
    change ENNReal.ofReal (V z.2 z.1 - _) ≤ _
    rw [eq]
    exact (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mpr (bounds i z touch).1)).trans le
  intro z board flat band
  change ENNReal.ofReal (_ - V z.2 z.1) ≤ _
  by_cases bad : z ∈ X ∪ N
  · have nn : 0 ≤ V z.2 z.1 := (pieces.field_cap (by positivity) _ _).1
    apply le_add_right
    apply le_add_left
    unfold extra
    rw [indicator_of_mem bad]
    exact ENNReal.ofReal_le_ofReal ((sub_le_self _ nn).trans band.2)
  obtain ⟨ok, i, touch, ht⟩ := survive z board (fun h => bad (.inl h)) flat band
  obtain ⟨_, eq, le⟩ := at_strip i (Ioo_subset_Icc_self ht)
    (open' z (fun h => bad (.inr h)) i touch)
  rw [eq]
  apply le_trans _ (add_le_add le le_rfl)
  apply le_trans _ (ENNReal.ofReal_add_le ..)
  apply ENNReal.ofReal_le_ofReal
  unfold k
  linarith only [(bounds i z touch).2 ok, floor i]

end SquarePacking.SquareCovering.Sharp
