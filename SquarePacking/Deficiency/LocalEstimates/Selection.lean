module

public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic.Linarith

/-! # A common subsequence of bounded monotone profiles

First take a cluster point in the full product. Only its discontinuities
and a rational dense set need to be retained in the countable product.
Monotonicity supplies convergence everywhere else.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace SquarePacking.Deficiency.LocalEstimates

private theorem squeeze {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {x : ℝ}
    (mono : ∀ n, Monotone (f n)) (cont : ContinuousAt g x)
    (rat : ∀ q : ℚ, Tendsto (fun n => f n q) atTop (𝓝 (g q))) :
    Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨r, pr, large⟩ := Metric.eventually_nhds_iff.mp
      (cont.eventually (lt_mem_nhds ha))
    obtain ⟨q, lo, hi⟩ := exists_rat_btwn (show x - r < x by linarith)
    have h : a < g q := large (y := (q : ℝ)) (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    filter_upwards [(rat q).eventually (lt_mem_nhds h)] with n hn
    exact lt_of_lt_of_le hn (mono n hi.le)
  intro a ha
  obtain ⟨r, pr, small⟩ := Metric.eventually_nhds_iff.mp
    (cont.eventually (gt_mem_nhds ha))
  obtain ⟨q, lo, hi⟩ := exists_rat_btwn (show x < x + r by linarith)
  have h : g q < a := small (y := (q : ℝ)) (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  filter_upwards [(rat q).eventually (gt_mem_nhds h)] with n hn
  exact lt_of_le_of_lt (mono n lo.le) hn

/-- A single subsequence serves all the profiles, including their jumps. -/
theorem monotone_selection {ι : Type} [Countable ι] {B : ℝ}
    (f : ℕ → ι → ℝ → ℝ) (mono : ∀ n i, Monotone (f n i))
    (bound : ∀ n i x, f n i x ∈ Icc (-B) B) :
    ∃ (k : ℕ → ℕ) (g : ι → ℝ → ℝ), StrictMono k ∧
      (∀ i, Monotone (g i)) ∧ ∀ i x, Tendsto (fun n => f (k n) i x) atTop (𝓝 (g i x)) := by
  let S := {g : ι → ℝ → ℝ | ∀ i x, g i x ∈ Icc (-B) B}
  have compact : IsCompact S :=
    isCompact_pi_infinite (s := fun _ : ι => {u : ℝ → ℝ | ∀ x, u x ∈ Icc (-B) B})
      fun _ => isCompact_pi_infinite (s := fun _ : ℝ => Icc (-B) B) fun _ => isCompact_Icc
  obtain ⟨g, _, cluster⟩ := compact.exists_mapClusterPt_of_frequently
    (show ∃ᶠ n in atTop, f n ∈ S from (Eventually.of_forall bound).frequently)
  have mg (i) : Monotone (g i) := by
    intro x y h
    have eval (z : ℝ) : Continuous (fun u : ι → ℝ → ℝ => u i z) :=
      (continuous_apply _).comp (continuous_apply _)
    exact (isClosed_le (eval x) (eval y)).mem_of_mapClusterPt cluster
      (Eventually.of_forall fun n => mono n i h)
  let D := Set.range (fun q : ℚ => (q : ℝ)) ∪ ⋃ i, {x | ¬ContinuousAt (g i) x}
  have dc : D.Countable := (countable_range _).union
    (countable_iUnion fun i => (mg i).countable_not_continuousAt)
  let : Countable D := dc.to_subtype
  let proj := fun (u : ι → ℝ → ℝ) (i : ι) (x : D) => u i x
  have cp : Continuous proj :=
    continuous_pi fun i => continuous_pi fun x => (continuous_apply _).comp (continuous_apply _)
  obtain ⟨k, hk, lim⟩ := (cluster.continuousAt_comp cp.continuousAt).tendsto_subseq
  refine ⟨k, g, hk, mg, ?_⟩
  intro i x
  have atD (z : ℝ) (hz : z ∈ D) :
      Tendsto (fun n => f (k n) i z) atTop (𝓝 (g i z)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lim i) ⟨z, hz⟩
  by_cases h : ContinuousAt (g i) x
  · exact squeeze (fun n => mono (k n) i) h (fun q => atD q (Or.inl ⟨q, rfl⟩))
  exact atD x (Or.inr (mem_iUnion.mpr ⟨i, h⟩))

end SquarePacking.Deficiency.LocalEstimates
