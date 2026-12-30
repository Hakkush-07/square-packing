/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
Modified for Square Packing: updated Real.eNorm lemma names for Mathlib 4.36.
-/
module

public import CenteredMaximal.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# A local variational principle for recursive constructions

Transport an integrable pattern with a prescribed mean to any square. The supremal successful
fraction at mean one is independent of the square size and position. Approaching fraction one at
a given threshold implies that the unrestricted weak type constant dominates that threshold.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace CenteredMaximal.Recursive

abbrev Plane := Fin 2 → ℝ

/-- A half-open square with lower left corner `a` and side length `s`. -/
def square (a : Plane) (s : ℝ) : Set Plane :=
  Set.univ.pi (fun i ↦ Set.Ico (a i) (a i + s))

theorem measurableSet_square (a : Plane) (s : ℝ) : MeasurableSet (square a s) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

theorem volume_square (a : Plane) {s : ℝ} (hs : 0 < s) :
    volume (square a s) = ENNReal.ofReal (s ^ 2) := by
  simp [square, volume_pi_pi, Real.volume_Ico, ENNReal.ofReal_pow hs.le]

theorem volumeReal_square (a : Plane) {s : ℝ} (hs : 0 < s) :
    volume.real (square a s) = s ^ 2 := by
  rw [measureReal_def, volume_square a hs, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Upper bounds are tested at arbitrary locations and scales. Each successful subset is
measurable, but it need not be the full superlevel set. -/
def scores (t : ℝ) : Set ℝ :=
  {p | ∃ (a : Plane) (s : ℝ) (f : Plane → ℝ) (E : Set Plane),
    0 < s ∧ Integrable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, x ∉ square a s → f x = 0) ∧
    (∫ x, f x) ≤ s ^ 2 ∧ MeasurableSet E ∧ E ⊆ square a s ∧
    (∀ x ∈ E, ENNReal.ofReal t < maximalFunction f x) ∧ p = volume.real E / s ^ 2}

/-- Supremal fraction of a square covered at level `t` with a unit average mass budget. -/
def best (t : ℝ) : ℝ := sSup (scores t)

private theorem zero_mem_scores (t : ℝ) : 0 ∈ scores t := by
  refine ⟨0, 1, 0, ∅, zero_lt_one, integrable_zero _ _ _, fun _ ↦ le_rfl, fun _ _ ↦ rfl,
    ?_, MeasurableSet.empty, empty_subset _, ?_, ?_⟩ <;> simp

private theorem score_le_one (t : ℝ) {p : ℝ} (hp : p ∈ scores t) : p ≤ 1 := by
  obtain ⟨a, s, f, E, hs, _, _, _, _, _, hsub, _, rfl⟩ := hp
  have hfin : volume (square a s) ≠ ∞ := by rw [volume_square a hs]; exact ENNReal.ofReal_ne_top
  rw [div_le_iff₀ (by positivity : 0 < s ^ 2), one_mul]
  exact (measureReal_mono hsub hfin).trans_eq (volumeReal_square a hs)

private theorem scores_bdd (t : ℝ) : BddAbove (scores t) :=
  ⟨1, fun _ h ↦ score_le_one t h⟩

theorem best_nonneg (t : ℝ) : 0 ≤ best t :=
  le_csSup (scores_bdd t) (zero_mem_scores t)

theorem best_le_one (t : ℝ) : best t ≤ 1 :=
  csSup_le ⟨0, zero_mem_scores t⟩ fun _ hp ↦ score_le_one t hp

theorem patch_le (t : ℝ) (a : Plane) {s : ℝ} (hs : 0 < s)
    {f : Plane → ℝ} {E : Set Plane} (hf : Integrable f) (hn : ∀ x, 0 ≤ f x)
    (hsupp : ∀ x, x ∉ square a s → f x = 0) (hmass : (∫ x, f x) ≤ s ^ 2)
    (hE : MeasurableSet E) (hsub : E ⊆ square a s)
    (hgood : ∀ x ∈ E, ENNReal.ofReal t < maximalFunction f x) :
    volume.real E ≤ best t * s ^ 2 := by
  apply (div_le_iff₀ (by positivity : 0 < s ^ 2)).mp
  exact le_csSup (scores_bdd t) ⟨a, s, f, E, hs, hf, hn, hsupp, hmass, hE, hsub, hgood, rfl⟩

/-- Change of variables by the map taking the new lower left corner to the old one. -/
private def pull (a b : Plane) (k : ℝ) (x : Plane) : Plane := b + k • (x - a)

private theorem integral_pull (a b : Plane) {k : ℝ} (hk : 0 < k) (f : Plane → ℝ) :
    (∫ x, f (pull a b k x)) = (k ^ 2)⁻¹ * ∫ x, f x := by
  unfold pull
  rw [integral_sub_right_eq_self (fun y : Plane ↦ f (b + k • y)) a,
    Measure.integral_comp_smul_of_nonneg volume (fun y : Plane ↦ f (b + y)) k (hR := hk.le),
    Module.finrank_fin_fun, smul_eq_mul, integral_add_left_eq_self]

private theorem integrable_pull (a b : Plane) {k : ℝ} (hk : 0 < k)
    {f : Plane → ℝ} (hf : Integrable f) : Integrable (f ∘ pull a b k) :=
  ((hf.comp_add_left b).comp_smul hk.ne').comp_sub_right a

private theorem measurable_pull (a b : Plane) (k : ℝ) : Measurable (pull a b k) := by
  unfold pull
  fun_prop

private theorem measureReal_pull (a b : Plane) {k : ℝ} (hk : 0 < k)
    {E : Set Plane} (hE : MeasurableSet E) :
    volume.real (pull a b k ⁻¹' E) = (k ^ 2)⁻¹ * volume.real E := by
  rw [← integral_indicator_one (hE.preimage (measurable_pull a b k)),
    ← integral_indicator_one hE, ← integral_pull a b hk]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : pull a b k x ∈ E <;> simp [hx]

private theorem pull_square (a b : Plane) {s k : ℝ} (hk : 0 < k) :
    pull a b k ⁻¹' square b (k * s) = square a s := by
  ext x
  simp only [mem_preimage, square, mem_univ_pi, mem_Ico, pull, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  apply forall_congr'
  intro i
  rw [le_add_iff_nonneg_right, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hk,
    mul_nonneg_iff_of_pos_left hk, sub_nonneg, sub_lt_iff_lt_add, add_comm s]

private theorem pull_ball (a b : Plane) {k : ℝ} (hk : 0 < k) (x : Plane) (r : ℝ) :
    pull a b k ⁻¹' closedBall (pull a b k x) r = closedBall x (r / k) := by
  ext y
  simp only [mem_preimage, mem_closedBall, pull, dist_add_left, dist_smul₀,
    Real.norm_of_nonneg hk.le, dist_sub_right, le_div_iff₀ hk, mul_comm k]

private theorem mass_eq {μ : Measure Plane} {f : Plane → ℝ}
    (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x) :
    (∫⁻ x, ‖f x‖ₑ ∂μ) = ENNReal.ofReal (∫ x, f x ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf (.of_forall hn)]
  exact lintegral_congr fun x ↦ Real.eNorm_of_nonneg (hn x)

private theorem mass_pull (a b : Plane) {k : ℝ} (hk : 0 < k)
    {f : Plane → ℝ} (hf : Integrable f) (hn : ∀ x, 0 ≤ f x)
    {E : Set Plane} (hE : MeasurableSet E) :
    (∫⁻ x in pull a b k ⁻¹' E, ‖(f ∘ pull a b k) x‖ₑ) =
      ENNReal.ofReal ((k ^ 2)⁻¹) * ∫⁻ x in E, ‖f x‖ₑ := by
  rw [mass_eq (integrable_pull a b hk hf).integrableOn (fun _ ↦ hn _),
    mass_eq hf.integrableOn hn, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (k ^ 2)⁻¹),
    ← integral_indicator (hE.preimage (measurable_pull a b k)),
    ← integral_indicator hE, ← integral_pull a b hk]
  congr 1

private theorem maximal_pull (a b : Plane) {k : ℝ} (hk : 0 < k)
    {f : Plane → ℝ} (hf : Integrable f) (hn : ∀ x, 0 ≤ f x) (x : Plane) :
    maximalFunction f (pull a b k x) ≤ maximalFunction (f ∘ pull a b k) x := by
  refine iSup₂_le fun r hr ↦ ?_
  apply le_trans _ (le_maximalFunction _ _ (div_pos hr hk))
  rw [← pull_ball a b hk, mass_pull a b hk hf hn measurableSet_closedBall,
    pull_ball a b hk, volume_closedBall_eq x (div_pos hr hk).le,
    volume_closedBall_eq _ hr.le]
  rw [show (2 * (r / k)) ^ 2 = (k ^ 2)⁻¹ * (2 * r) ^ 2 by
        rw [← mul_div_assoc, div_pow, div_eq_inv_mul],
    ENNReal.ofReal_mul (by positivity : 0 ≤ (k ^ 2)⁻¹), ENNReal.mul_inv
      (.inr ENNReal.ofReal_ne_top) (.inl ENNReal.ofReal_ne_top),
    mul_comm (ENNReal.ofReal ((k ^ 2)⁻¹))⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel_left (by positivity) ENNReal.ofReal_ne_top]

private theorem max_mono {f g : Plane → ℝ} (hn : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x)
    (x : Plane) : maximalFunction f x ≤ maximalFunction g x := by
  refine iSup₂_le fun r hr ↦ le_trans ?_ (le_maximalFunction _ _ hr)
  refine mul_le_mul_right (lintegral_mono ?_) _
  intro y
  change ‖f y‖ₑ ≤ ‖g y‖ₑ
  rw [Real.eNorm_of_nonneg (hn y), Real.eNorm_of_nonneg ((hn y).trans (hfg y))]
  exact ENNReal.ofReal_le_ofReal (hfg y)

private theorem fill_budget (a : Plane) {s : ℝ} (hs : 0 < s)
    {f : Plane → ℝ} (hf : Integrable f) (hn : ∀ x, 0 ≤ f x)
    (hsupp : ∀ x, x ∉ square a s → f x = 0) (hmass : (∫ x, f x) ≤ s ^ 2) :
    ∃ g : Plane → ℝ, Integrable g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x, x ∉ square a s → g x = 0) ∧ (∫ x, g x) = s ^ 2 ∧
      ∀ x, maximalFunction f x ≤ maximalFunction g x := by
  let c := (s ^ 2 - ∫ x, f x) / s ^ 2
  let h := (square a s).indicator (fun _ ↦ c)
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hmass) (sq_nonneg _)
  have hh : ∀ x, 0 ≤ h x := fun x ↦ indicator_nonneg (fun _ _ ↦ hc) x
  have hi : Integrable h := by
    apply IntegrableOn.integrable_indicator _ (measurableSet_square a s)
    exact integrableOn_const (by rw [volume_square a hs]; exact ENNReal.ofReal_ne_top)
  refine ⟨f + h, hf.add hi, fun x ↦ add_nonneg (hn x) (hh x), ?_, ?_,
    max_mono hn (fun x ↦ le_add_of_nonneg_right (hh x))⟩
  · intro x hx
    simp [h, hx, hsupp x hx]
  · rw [integral_add' hf hi]
    unfold h
    rw [integral_indicator (measurableSet_square a s), setIntegral_const,
      volumeReal_square a hs, smul_eq_mul]
    unfold c
    rw [mul_div_cancel₀ _ (by positivity : s ^ 2 ≠ 0)]
    ring

/-- Realise a score arbitrarily close to the optimum with exactly unit average density on
a specified square. A copy can be inserted even at sites unrelated to the original pattern. -/
theorem exists_patch (t : ℝ) (a : Plane) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∃ (f : Plane → ℝ) (E : Set Plane), Integrable f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x, x ∉ square a s → f x = 0) ∧ (∫ x, f x) = s ^ 2 ∧
      MeasurableSet E ∧ E ⊆ square a s ∧
      (∀ x ∈ E, ENNReal.ofReal t < maximalFunction f x) ∧
      (best t - ε) * s ^ 2 ≤ volume.real E := by
  obtain ⟨p, hp, hlt⟩ := exists_lt_of_lt_csSup ⟨0, zero_mem_scores t⟩
    (show best t - ε < best t from sub_lt_self _ hε)
  obtain ⟨b, r, f, E, hr, hf, hn, hsupp, hmass, hE, hsub, hgood, rfl⟩ := hp
  let k := r / s
  have hk : 0 < k := div_pos hr hs
  have hsq : pull a b k ⁻¹' square b r = square a s := by
    simpa only [k, div_mul_cancel₀ _ hs.ne'] using pull_square a b (s := s) hk
  have hpull : ∀ x, x ∉ square a s → (f ∘ pull a b k) x = 0 := by
    intro x hx
    rw [← hsq, mem_preimage] at hx
    exact hsupp _ hx
  have hscale : (k ^ 2)⁻¹ * r ^ 2 = s ^ 2 := by
    unfold k
    rw [div_pow, inv_div, div_mul_cancel₀ _ (by positivity : r ^ 2 ≠ 0)]
  have hmass' : (∫ x, (f ∘ pull a b k) x) ≤ s ^ 2 := by
    simp only [Function.comp_apply]
    rw [integral_pull a b hk]
    exact (mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ (k ^ 2)⁻¹)).trans_eq hscale
  obtain ⟨g, hg, hg₀, hgs, hgm, hmax⟩ :=
    fill_budget a hs (integrable_pull a b hk hf) (fun _ ↦ hn _) hpull hmass'
  refine ⟨g, pull a b k ⁻¹' E, hg, hg₀, hgs, hgm, hE.preimage (measurable_pull a b k),
    (preimage_mono hsub).trans_eq hsq, ?_, ?_⟩
  · intro x hx
    exact (hgood _ hx).trans_le ((maximal_pull a b hk hf hn x).trans (hmax x))
  · rw [measureReal_pull a b hk hE, ← hscale, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity : 0 < r ^ 2)).mp hlt.le)
      (by positivity)

/-- If unit-mean square patterns can cover almost the entire square, the ambient weak
type constant is at least the threshold. -/
theorem weak_of_best {t : ℝ} (hb : best t = 1) :
    ENNReal.ofReal t ≤ weakTypeConstant 2 := by
  apply le_weakTypeConstant
  intro C hC
  by_cases htop : C = ∞
  · exact htop.symm ▸ le_top
  apply (ENNReal.ofReal_le_iff_le_toReal htop).mpr
  by_contra! hlt
  have ht : 0 < t := lt_of_le_of_lt ENNReal.toReal_nonneg hlt
  let ε := (t - C.toReal) / (2 * t)
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  obtain ⟨f, E, hf, hn, _, hm, _, _, he, hv⟩ := exists_patch t 0 zero_lt_one hε
  have hvol : ENNReal.ofReal t * volume E ≤ C := by
    calc
      _ ≤ ENNReal.ofReal t * volume {x | ENNReal.ofReal t < maximalFunction f x} :=
        mul_le_mul_right (measure_mono fun _ hx ↦ he _ hx) _
      _ ≤ C * ∫⁻ x, ‖f x‖ₑ := hC _ hf _
      _ = C := by rw [mass_eq hf hn, hm]; simp
  have hreal := ENNReal.toReal_mono htop hvol
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le, ← measureReal_def] at hreal
  rw [hb, one_pow, mul_one] at hv
  have hle := (mul_le_mul_of_nonneg_left hv ht.le).trans hreal
  have heq : t * ε = (t - C.toReal) / 2 := by unfold ε; field_simp
  linarith

end CenteredMaximal.Recursive
