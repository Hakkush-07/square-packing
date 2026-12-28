module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ResetWindow
public import SquarePacking.WastedSpace.SharpWaste.Gap.PairResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparing the actual and nominal turning times on windows ending outside -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Filter

/-- Time errors on windows ending off can be charged to the deletion measure,
even when an arbitrary number of pieces has been deleted. The times are signed. -/
theorem off_clock {n : ℕ} (I : ℕ → Set ℝ) (hi : ∀ i ≤ n, MeasurableSet (I i))
    (d : ℕ → ℝ) (t : ℕ → ℝ → ℝ) (U : Set ℝ) (mu : MeasurableSet U) (off : Disjoint U (I n))
    {e : ℝ}
    (close : ∀ z ∈ U, (∑ i ∈ Finset.range n, |t i z - d i|) ≤ e) :
    (∫⁻ z in U, ENNReal.ofReal |∑ i ∈ Finset.range n,
      (t i z - d i) * (I i).indicator (fun _ => (1 : ℝ)) z|) ≤
      ENNReal.ofReal e * ∑ i ∈ Finset.range n, volume (deletions I i) := by
  let D := visited I n \ I n
  have meas : MeasurableSet D :=
    (MeasurableSet.biUnion (to_countable (Iic n)) hi).diff (hi n le_rfl)
  let f := fun z => ENNReal.ofReal |∑ i ∈ Finset.range n,
      (t i z - d i) * (I i).indicator (fun _ => (1 : ℝ)) z|
  have bound (z : ℝ) : U.indicator f z ≤ D.indicator (fun _ => ENNReal.ofReal e) z := by
    by_cases hz : z ∈ U
    · rw [indicator_of_mem hz]
      by_cases hit : z ∈ visited I n
      · rw [indicator_of_mem (show z ∈ D from ⟨hit,disjoint_left.mp off hz⟩)]
        apply ENNReal.ofReal_le_ofReal
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans (close z hz))
        intro i _
        by_cases h : z ∈ I i <;> simp [h]
      have zero : (∑ i ∈ Finset.range n,
          (t i z - d i) * (I i).indicator (fun _ => (1 : ℝ)) z) = 0 := by
        refine Finset.sum_eq_zero fun i h => ?_
        have no : z ∉ I i := fun h' => hit (mem_iUnion₂.mpr ⟨i,(Finset.mem_range.mp h).le,h'⟩)
        simp [no]
      simp [f,zero]
    rw [indicator_of_notMem hz]
    exact zero_le
  have step := lintegral_mono (μ := volume) bound
  rw [lintegral_indicator meas, setLIntegral_const] at step
  rw [lintegral_indicator mu] at step
  exact step.trans (mul_le_mul_right (excess_union I volume n) _)

private theorem turn_comparison {Q q H : ℝ → ℝ}
    (mQ : Measurable Q) (mq : Measurable q) (mh : Measurable H)
    {l : ℝ} (pl : 0 < l) {A X : Set ℝ} (ma : MeasurableSet A) (mx : MeasurableSet X)
    (padded : ∀ x ∈ A, ∀ t ∈ Icc 0 l, x + t ∈ X) :
    let μ := offsetPairs l
    (∫⁻ x in A, meanTurn Q μ x) ≤
      2 * (∫⁻ z in X, ENNReal.ofReal |Q z - q z - H z|) +
        (∫⁻ x in A, meanTurn H μ x) + ∫⁻ x in A, meanTurn q μ x := by
  intro μ
  let inst : IsProbabilityMeasure μ := pair_probability pl
  let E := fun z => ENNReal.ofReal |Q z - q z - H z|
  have me : Measurable E := ((mQ.sub mq).sub mh).norm.ennreal_ofReal
  have first : Measurable (Function.uncurry fun x => fun z : Point => E (x + z.1)) :=
    me.comp (measurable_fst.add measurable_snd.fst)
  have second : Measurable (Function.uncurry fun x => fun z : Point => E (x + z.2)) :=
    me.comp (measurable_fst.add measurable_snd.snd)
  have both : Measurable (fun x => (∫⁻ z, E (x + z.1) ∂μ) + (∫⁻ z, E (x + z.2) ∂μ)) :=
    first.lintegral_prod_right.add second.lintegral_prod_right
  have delta : Measurable (Function.uncurry fun x => fun z : Point =>
      ENNReal.ofReal |H (x + z.1) - H (x + z.2)|) :=
    ((mh.comp (measurable_fst.add measurable_snd.fst)).sub
      (mh.comp (measurable_fst.add measurable_snd.snd))).norm.ennreal_ofReal
  have hmean : Measurable (meanTurn H μ) := delta.lintegral_prod_right
  apply le_trans _ (add_le_add (add_le_add (shifted_errors pl me ma mx padded) le_rfl) le_rfl)
  rw [add_assoc,← lintegral_add_left hmean,← lintegral_add_left both]
  apply lintegral_mono
  intro x
  have mf : Measurable (fun z : Point => E (x + z.1)) :=
    me.comp (measurable_const.add measurable_fst)
  have ms : Measurable (fun z : Point => E (x + z.2)) :=
    me.comp (measurable_const.add measurable_snd)
  have md : Measurable (fun z : Point => ENNReal.ofReal |H (x + z.1) - H (x + z.2)|) :=
    ((mh.comp (measurable_const.add measurable_fst)).sub
      (mh.comp (measurable_const.add measurable_snd))).norm.ennreal_ofReal
  dsimp only [meanTurn]
  rw [add_assoc,← lintegral_add_left md,← lintegral_add_left ms,
    ← lintegral_add_left mf]
  apply lintegral_mono
  intro z
  let u := x + z.1
  let v := x + z.2
  have cost : |Q u - Q v| ≤ |Q u - q u - H u| + |Q v - q v - H v| +
      |H u - H v| + |q u - q v| := by
    rw [show Q u - Q v = (Q u - q u - H u - (Q v - q v - H v)) + (H u - H v) +
      (q u - q v) by ring]
    exact (abs_add_le ..).trans (add_le_add_left
      ((abs_add_le ..).trans (add_le_add_left (abs_sub ..) _)) _)
  apply (ENNReal.ofReal_le_ofReal cost).trans
  rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _),
    ENNReal.ofReal_add (by positivity) (abs_nonneg _),
    ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  simp only [add_assoc]
  exact le_rfl

/-- Use the nominal fine-step durations d on resets and d = 0 on growth blocks.
The latter suppresses the endpoint cost, leaving only the exceptional deletions.
In either case only paths outside the last interval pay for timing errors. -/
theorem history_window {n : ℕ} (I : ℕ → Set ℝ) (hi : ∀ i ≤ n, OrdConnected (I i))
    (lo : ∀ i < n, BddBelow (I i)) (up : ∀ i < n, BddAbove (I i))
    (d : ℕ → ℝ) (t : ℕ → ℝ → ℝ) (mt : ∀ i < n, Measurable (t i))
    {l e : ℝ} (pl : 0 < l) {A X : Set ℝ} (ma : MeasurableSet A) (mx : MeasurableSet X)
    (padded : ∀ x ∈ A, ∀ u ∈ Icc 0 l, x + u ∈ X) (off : Disjoint X (I n))
    (close : ∀ z ∈ X, (∑ i ∈ Finset.range n, |t i z - d i|) ≤ e)
    {Q q : ℝ → ℝ} (mQ : Measurable Q) (mq : Measurable q) :
    let μ := offsetPairs l
    let T := fun z => ∑ i ∈ Finset.range n, t i z * (I i).indicator (fun _ => (1 : ℝ)) z
    (∫⁻ x in A, meanTurn Q μ x) ≤
      2 * ((∫⁻ z in X, ENNReal.ofReal |Q z - q z - T z|) +
        ENNReal.ofReal e * ∑ i ∈ Finset.range n, volume (deletions I i)) +
      ENNReal.ofReal ((∑ i ∈ Finset.range n, |d i|) * (2 * l)) +
      ∫⁻ x in A, meanTurn q μ x := by
  intro μ T
  let H := fun z => ∑ i ∈ Finset.range n, d i * (I i).indicator (fun _ => (1 : ℝ)) z
  have mi (i) (h : i ≤ n) := (hi i h).measurableSet
  have mh : Measurable H := Finset.measurable_sum _ fun i h => measurable_const.mul
    (measurable_const.indicator (mi _ (Finset.mem_range.mp h).le))
  have mT : Measurable T := Finset.measurable_sum _ fun i h => (mt i (Finset.mem_range.mp h)).mul
    (measurable_const.indicator (mi _ (Finset.mem_range.mp h).le))
  let inst := pair_probability pl
  have price := reset_window (Finset.range n) I (fun i h => hi i (Finset.mem_range.mp h).le)
    (fun i h => lo i (Finset.mem_range.mp h)) (fun i h => up i (Finset.mem_range.mp h))
    d pl.le A μ (offset_support pl)
  refine (turn_comparison mQ mq mh pl ma mx padded).trans
    (add_le_add (add_le_add (mul_le_mul_right ?_ _) price) le_rfl)
  apply le_trans _ (add_le_add le_rfl (off_clock I mi d t X mx off close))
  have mr : Measurable (fun z => ENNReal.ofReal |Q z - q z - T z|) :=
    ((mQ.sub mq).sub mT).norm.ennreal_ofReal
  rw [← lintegral_add_left mr]
  apply lintegral_mono
  intro z
  simp only [sub_mul,Finset.sum_sub_distrib]
  exact (ENNReal.ofReal_le_ofReal (abs_sub_le (Q z - q z) (T z) (H z))).trans
    ENNReal.ofReal_add_le

end SquarePacking.WastedSpace.SharpWaste.Gap
