module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Peak
import Mathlib.Tactic.Linarith

/-! # A long profile with nearly minimal variation

Two visits to height h with a drop to v in between cost at least
4h − 2v in total variation if the profile starts and ends at zero.
The interval is the hull of all visits, including separated ones.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

private theorem split_at (f : ℝ → ℝ) {l t r : ℝ} (lt : l ≤ t) (tr : t ≤ r) :
    eVariationOn f (Icc l t) + eVariationOn f (Icc t r) = eVariationOn f (Icc l r) := by
  simpa only [univ_inter] using eVariationOn.Icc_add_Icc f lt tr (mem_univ _)

private theorem step_cost (f : ℝ → ℝ) {u v : ℝ} (uv : u ≤ v) :
    ENNReal.ofReal |f u - f v| ≤ eVariationOn f (Icc u v) := by
  rw [← Real.dist_eq,← edist_dist]
  exact eVariationOn.edist_le f (left_mem_Icc.mpr uv) (right_mem_Icc.mpr uv)

/-- A drop between two high values costs twice the depth of the drop. -/
theorem between_peaks {f : ℝ → ℝ} {l u t v r A h : ℝ} (na : 0 ≤ A)
    (left : f l = 0) (right : f r = 0) (lu : l ≤ u) (ut : u ≤ t)
    (tv : t ≤ v) (vr : v ≤ r) (hu : h ≤ f u) (hv : h ≤ f v)
    (paid : eVariationOn f univ ≤ ENNReal.ofReal (2 * A)) :
    2 * h - A ≤ f t := by
  have step := add_le_add (add_le_add (step_cost f lu) (step_cost f ut))
    (add_le_add (step_cost f tv) (step_cost f vr))
  rw [split_at f lu ut,split_at f tv vr,split_at f (lu.trans ut) (tv.trans vr),
    ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
    ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at step
  have bound := (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ 2 * A by positivity)).mp
    (step.trans ((eVariationOn.mono _ (subset_univ _)).trans paid))
  linarith only [bound,left,right,hu,hv,neg_le_abs (f l - f u),le_abs_self (f u - f t),
    neg_le_abs (f t - f v),le_abs_self (f v - f r)]

/-- Once the threshold h is reached, all its visits lie in one interval
where the profile stays above 2h − A. Only the variation below μ is needed. -/
theorem principal_interval {f : ℝ → ℝ} {l r μ A h : ℝ}
    (cf : Continuous f) (out : ∀ x, x ≤ l ∨ r ≤ x → f x = 0)
    (ph : 0 < h) (ha : h ≤ A) (lt : A < μ)
    (paid : eVariationOn (fun t => min (f t) μ) univ ≤ ENNReal.ofReal (2 * A))
    (hit : ∃ x, h ≤ f x) :
    ∃ u v, u ≤ v ∧ h ≤ f u ∧ h ≤ f v ∧
      (∀ t ∈ Icc u v, 2 * h - A ≤ f t ∧ f t ≤ A) ∧
      (∀ t ∉ Icc u v, f t < h) := by
  have na := (ph.trans_le ha).le
  have nm := na.trans lt.le
  have cap (t : ℝ) : f t ≤ A := by
    have k := peak_bound (f := fun t => min (f t) μ)
      (show t ∈ Icc (min t l) (max t r) from ⟨min_le_left ..,le_max_left ..⟩)
      (by rw [out _ (.inl (min_le_right ..)),min_eq_left nm])
      (by rw [out _ (.inr (le_max_right ..)),min_eq_left nm])
    have bound := (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ 2 * A by positivity)).mp
      (k.trans ((eVariationOn.mono _ (subset_univ _)).trans paid))
    exact (min_le_iff.mp (show min (f t) μ ≤ A by linarith only [bound])).resolve_right
      (not_le.mpr lt)
  have eq : (fun t => min (f t) μ) = f := funext fun t => min_eq_left ((cap t).trans lt.le)
  rw [eq] at paid
  let S := {x | h ≤ f x}
  have sub : S ⊆ Icc l r := by
    intro t ht
    have good (bad : t ≤ l ∨ r ≤ t) : False :=
      ph.not_ge ((show h ≤ f t from ht).trans_eq (out _ bad))
    exact ⟨le_of_not_ge (fun p => good (.inl p)),le_of_not_ge (fun p => good (.inr p))⟩
  have compact : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_le continuous_const cf) sub
  obtain ⟨u,lu⟩ := compact.exists_isLeast hit
  obtain ⟨v,gv⟩ := compact.exists_isGreatest hit
  refine ⟨u,v,lu.2 gv.1,lu.1,gv.1,?_,fun t ht => lt_of_not_ge
    (fun h => ht ⟨lu.2 h,gv.2 h⟩)⟩
  intro t ht
  exact ⟨between_peaks na (out l (.inl le_rfl)) (out r (.inr le_rfl)) (sub lu.1).1
    ht.1 ht.2 (sub gv.1).2 lu.1 gv.1 paid,cap _⟩

/-- On a retained long window with low variation at most 2(a+ε)d, all
visits to (a−τ)d lie in a single interval above (a−2τ−ε)d. The existence
of a visit and the variation bound are hypotheses for this one window. -/
theorem long_interval {n : ℕ} {L δ ρ η κ B H : ℝ}
    {P : Packing (Fin n) L L} {Q : Tube P.pinwheelCompletion δ} {R : Work}
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (ready : Q.Ready R ρ η κ B H) (flat : Q.slope = 0) (id' : Q.transform = id)
    {a τ ε d μ : ℝ} (pd : 0 < d) (nt : 0 ≤ τ) (lt : τ < a) (ne : 0 ≤ ε)
    (cutoff : (a + ε) * d < μ)
    (paid : eVariationOn (fun t => min (Q.clipped R t) μ) univ ≤
      ENNReal.ofReal (2 * ((a + ε) * d)))
    (hit : ∃ x, (a - τ) * d ≤ Q.clipped R x) :
    ∃ u v, u ≤ v ∧ (a - τ) * d ≤ Q.clipped R u ∧ (a - τ) * d ≤ Q.clipped R v ∧
      (∀ t ∈ Icc u v, (a - 2 * τ - ε) * d ≤ Q.clipped R t ∧ Q.clipped R t ≤ (a + ε) * d) ∧
      (∀ t ∉ Icc u v, Q.clipped R t < (a - τ) * d) := by
  have eq : Q.value R = Q.clipped R := by unfold Tube.value profile; rw [id']; rfl
  have cont := ready.continuous (P.pinwheelCompletion_disjoint hl hl) hp
  rw [eq] at cont
  have zero (t : ℝ) (out : t ≤ -2 ∨ L + 2 ≤ t) : Q.clipped R t = 0 := by
    rw [Tube.clipped,Tube.patched_zero hl hp hs out,flat,sub_zero,abs_zero,cut,
      max_eq_right (sub_nonpos.mpr (div_nonneg ready.floor ready.weight.pos.le))]
  have h := principal_interval cont zero (mul_pos (sub_pos.mpr lt) pd)
    (mul_le_mul_of_nonneg_right (by linarith only [nt,ne]) pd.le) cutoff paid hit
  rwa [show (a - 2 * τ - ε) * d = 2 * ((a - τ) * d) - (a + ε) * d by ring]

end SquarePacking.WastedSpace.SharpWaste.Spans
