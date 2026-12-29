module

public import SquarePacking.Deficiency.LocalEstimates.Restriction
public import SquarePacking.Deficiency.LocalEstimates.Selection
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Compactness on moving strips

Add the cumulative variation to a signed profile to obtain a monotone
function. Select both monotone parts together for every sampled column
and every strip. This only uses the one-dimensional line budget.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.LocalEstimates

open SquarePacking.WastedSpace.SharpWaste.Spans

open Filter Topology
open scoped Interval

variable {K : ℝ}

private theorem parts {f w : ℝ → ℝ} {d a R L : ℝ} (pd : 0 < d) (nr : 0 ≤ R)
    (h : RegularLine f w (K * d) L) :
    ∃ p : Bool → ℝ → ℝ, (∀ b, Monotone (p b)) ∧
      (∀ b x, p b x ∈ Icc (-(2 * K)) (2 * K)) ∧
      ∀ x, f (a + R * x) / d = p true x - p false x := by
  let V := fun x => ∫ t in Iic x, w t
  have size (x) : V x ∈ Icc 0 (K * d) :=
    ⟨integral_nonneg h.nn, (setIntegral_le_integral h.int (ae_of_all _ h.nn)).trans h.bound⟩
  have step {x y} (xy : x ≤ y) : |f x - f y| ≤ V y - V x := by
    have le := h.step x y
    rw [uIcc_of_le xy, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le xy,
      ← intervalIntegral.integral_Iic_sub_Iic h.int.integrableOn h.int.integrableOn] at le
    exact le
  let z := fun x => a + R * x
  have inc : Monotone z := fun _ _ le => add_le_add le_rfl (mul_le_mul_of_nonneg_left le nr)
  refine ⟨fun b x => (V (z x) + if b then f (z x) else 0) / d, ?_, ?_, ?_⟩
  · intro b x y xy
    have l := (le_abs_self _).trans (step (inc xy))
    have m := (abs_nonneg _).trans (step (inc xy))
    apply div_le_div_of_nonneg_right _ pd.le
    cases b <;> simp <;> linarith
  · intro b x
    have hi := abs_le.mp (h.max_bound (z x))
    have v := size (z x)
    rw [mem_Icc, le_div_iff₀ pd, div_le_iff₀ pd]
    cases b <;> simp <;> constructor <;> linarith [hi.1, hi.2, v.1, v.2]
  intro x
  simp [z]
  ring

private theorem dominated {f : ℕ → ℝ → ℝ} (m : ∀ n, Measurable (f n))
    (h : ∀ n x, |f n x| ≤ K) (lim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in Icc (0 : ℝ) 1, f n x) atTop (𝓝 0) := by
  have hd := tendsto_integral_of_dominated_convergence (F := f) (f := fun _ => 0)
    (μ := volume.restrict (Icc (0 : ℝ) 1)) (fun _ => K)
    (fun n => (m n).aestronglyMeasurable) (integrableOn_const measure_Icc_lt_top.ne)
    (fun n => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h n x)
    (ae_of_all _ lim)
  simpa using hd

private theorem local_squeeze {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {x : ℝ}
    (mono : ∀ n, Monotone (f n)) (cont : ContinuousAt g x)
    (lim : ∀ y, Tendsto (fun n => f n y) atTop (𝓝 (g y))) {ε : ℝ} (pe : 0 < ε) :
    ∃ h > (0 : ℝ), ∀ᶠ n in atTop, ∀ y, |y - x| ≤ h → |f n y - g x| ≤ ε := by
  obtain ⟨r, pr, b⟩ := Metric.continuousAt_iff.mp cont ε pe
  have left := b (show dist (x - r / 2) x < r by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have right := b (show dist (x + r / 2) x < r by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq, abs_lt] at left right
  have lo : g x - ε < g (x - r / 2) := by linarith
  have hi : g (x + r / 2) < g x + ε := by linarith
  refine ⟨r / 2, by positivity, ?_⟩
  filter_upwards [(lim _).eventually (lt_mem_nhds lo), (lim _).eventually (gt_mem_nhds hi)]
    with n hn kn
  intro y hy
  rw [abs_le] at hy ⊢
  have a := mono n (show x - r / 2 ≤ y by linarith)
  have b := mono n (show y ≤ x + r / 2 by linarith)
  constructor <;> linarith

/-- A common subsequence works even for countably many columns. The
limit is a difference of monotone functions, with signed L¹ convergence
and L² convergence of the magnitudes on the rescaled strip. At almost
all heights the approximation holds on an entire neighborhood. -/
theorem local_profile_limits {ι : Type} [Countable ι] {f w : ℕ → ι → ℝ → ℝ}
    {d R L : ℕ → ℝ} (a : ℕ → ι → ℝ) (pd : ∀ n, 0 < d n) (nr : ∀ n, 0 ≤ R n)
    (lines : ∀ n i, RegularLine (f n i) (w n i) (K * d n) (L n)) :
    let v := fun n i x => f n i (a n i + R n * x) / d n
    ∃ (k : ℕ → ℕ) (u : ι → ℝ → ℝ), StrictMono k ∧
      (∀ᵐ x : ℝ, ∀ i, ∀ ε > (0 : ℝ), ∃ h > (0 : ℝ), ∀ᶠ n in atTop,
        ∀ y, |y - x| ≤ h → |v (k n) i y - u i x| ≤ ε) ∧
      ∀ i, (∃ p q : ℝ → ℝ, Monotone p ∧ Monotone q ∧ u i = p - q) ∧
        (∀ x, |u i x| ≤ K) ∧
        (∀ x, Tendsto (fun n => v (k n) i x) atTop (𝓝 (u i x))) ∧
        Tendsto (fun n => ∫ x in Icc (0 : ℝ) 1, |v (k n) i x - u i x|) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ x in Icc (0 : ℝ) 1, (|v (k n) i x| - |u i x|) ^ 2) atTop (𝓝 0) := by
  intro v
  choose p inc size eq using fun n i => parts (a := a n i) (pd n) (nr n) (lines n i)
  obtain ⟨k, g, hk, mg, lim⟩ := monotone_selection
    (fun n (j : ι × Bool) => p n j.1 j.2) (fun n j => inc n j.1 j.2)
    (fun n j x => size n j.1 j.2 x)
  let u := fun i => g (i, true) - g (i, false)
  refine ⟨k, u, hk, ?_, ?_⟩
  · have ok : ∀ᵐ x : ℝ, ∀ j, ContinuousAt (g j) x := by
      rw [ae_all_iff]
      intro j
      exact (ae_iff.mpr ((mg j).countable_not_continuousAt.measure_zero volume))
    filter_upwards [ok] with x hx
    intro i ε pe
    have half : 0 < ε / 2 := by positivity
    obtain ⟨a₁, pa, low⟩ := local_squeeze (fun n => inc (k n) i true) (hx (i, true))
      (lim (i, true)) half
    obtain ⟨b, pb, high⟩ := local_squeeze (fun n => inc (k n) i false) (hx (i, false))
      (lim (i, false)) half
    refine ⟨min a₁ b, lt_min pa pb, ?_⟩
    filter_upwards [low, high] with n hn kn
    intro y hy
    rw [le_min_iff] at hy
    change |f (k n) i (a (k n) i + R (k n) * y) / d (k n) -
      (g (i, true) x - g (i, false) x)| ≤ ε
    rw [eq, abs_le]
    constructor <;> linarith [abs_le.mp (hn y hy.1), abs_le.mp (kn y hy.2)]
  intro i
  have point (x) : Tendsto (fun n => v (k n) i x) atTop (𝓝 (u i x)) :=
    ((lim (i, true) x).sub (lim (i, false) x)).congr'
      (Eventually.of_forall fun n => (eq (k n) i x).symm)
  have bound (n x) : |v n i x| ≤ K := by
    unfold v
    rw [abs_div, abs_of_pos (pd n), div_le_iff₀ (pd n)]
    exact (lines n i).max_bound _
  have cap (x) : |u i x| ≤ K := le_of_tendsto (point x).abs
    (Eventually.of_forall fun n => bound (k n) x)
  have mv (n) : Measurable (v n i) :=
    ((lines n i).cont.measurable.comp
      (measurable_const.add (measurable_const.mul measurable_id'))).div_const _
  have mu : Measurable (u i) := (mg _).measurable.sub (mg _).measurable
  have delta (n x) : |v n i x - u i x| ≤ 2 * K :=
    (abs_sub ..).trans ((add_le_add (bound n x) (cap x)).trans_eq (two_mul _).symm)
  refine ⟨⟨_, _, mg (i, true), mg (i, false), rfl⟩, cap, point, ?_, ?_⟩
  · refine dominated (K := 2 * K) (fun n =>
      continuous_abs.measurable.comp ((mv (k n)).sub mu)) (fun n x => ?_) ?_
    · rw [abs_abs]
      exact delta _ _
    intro x
    simpa using ((point x).sub_const (u i x)).abs
  refine dominated (K := (2 * K) ^ 2)
    (fun n => ((continuous_abs.measurable.comp (mv (k n))).sub
      (continuous_abs.measurable.comp mu)).pow_const 2) (fun n x => ?_) ?_
  · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_abs_sub_abs_le ..).trans (delta _ _)) 2
  intro x
  simpa using (((point x).abs.sub_const |u i x|).pow 2)

/-- A common subsequence works even for countably many columns. The
limit is a difference of monotone functions, with signed L¹ convergence
and L² convergence of the magnitudes on the rescaled strip. -/
theorem profile_limits {ι : Type} [Countable ι] {f w : ℕ → ι → ℝ → ℝ}
    {d R L : ℕ → ℝ} (a : ℕ → ι → ℝ) (pd : ∀ n, 0 < d n) (nr : ∀ n, 0 ≤ R n)
    (lines : ∀ n i, RegularLine (f n i) (w n i) (K * d n) (L n)) :
    let v := fun n i x => f n i (a n i + R n * x) / d n
    ∃ (k : ℕ → ℕ) (u : ι → ℝ → ℝ), StrictMono k ∧
      ∀ i, (∃ p q : ℝ → ℝ, Monotone p ∧ Monotone q ∧ u i = p - q) ∧
        (∀ x, |u i x| ≤ K) ∧
        (∀ x, Tendsto (fun n => v (k n) i x) atTop (𝓝 (u i x))) ∧
        Tendsto (fun n => ∫ x in Icc (0 : ℝ) 1, |v (k n) i x - u i x|) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ x in Icc (0 : ℝ) 1, (|v (k n) i x| - |u i x|) ^ 2) atTop (𝓝 0) := by
  obtain ⟨k, u, hk, _, proof⟩ := local_profile_limits a pd nr lines
  exact ⟨k, u, hk, proof⟩

end SquarePacking.Deficiency.LocalEstimates
