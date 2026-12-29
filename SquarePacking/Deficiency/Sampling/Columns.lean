module

public import SquarePacking.Deficiency.Sampling.Selection
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One cap budget and one ordered sample

The two sides partition the length measure. Each pays only for its own
part of the exceptional set and of the cap integral. The cap indices keep
their witnesses, while the spatial list contains each chosen column once.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Deficiency.Sampling

variable {X : Type*} {m : ℕ} {A ε ρ p : ℝ} {a q θ : X → ℝ} {s B : Set X}

/-- A selected column must be good, lie on its assigned side and satisfy
its own cap. A skipped level does not occupy a spatial position. -/
def Admissible (s B : Set X) (a : X → ℝ) (A : ℝ) (m : ℕ) (v : ℕ → Option X) : Prop :=
  ∀ i < m, ∀ x, v i = some x → x ∈ s ∧ x ∉ B ∧ a x ≤ (i + 1 : ℝ) * (A / (m + 1 : ℝ))

section Order

variable [LinearOrder X] {l r : ℕ → Option X}

def columns (m : ℕ) (v : ℕ → Option X) : List X :=
  (Finset.eraseNone ((Finset.range m).image v)).sort (· ≤ ·)

theorem mem_columns {x : X} :
    x ∈ columns m l ↔ ∃ i < m, l i = some x := by
  simp [columns, Finset.mem_sort, Finset.mem_eraseNone]

theorem columns_strict (m : ℕ) (v : ℕ → Option X) :
    (columns m v).Pairwise (· < ·) :=
  List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _)

/-- In particular there is no double counting at the shared endpoint. -/
theorem joint_order (hs : IsLowerSet s) (hl : Admissible s B a A m l)
    (hr : Admissible sᶜ B a A m r) :
    (columns m l ++ columns m r).Pairwise (· < ·) := by
  refine List.pairwise_append.mpr ⟨columns_strict _ _, columns_strict _ _, ?_⟩
  intro x hx y hy
  obtain ⟨i, hi, ei⟩ := mem_columns.mp hx
  obtain ⟨j, hj, ej⟩ := mem_columns.mp hy
  exact lt_of_not_ge fun h => (hr j hj y ej).1 (hs h (hl i hi x ei).1)

end Order

variable [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

private theorem rescale {e b : ℝ} {v : ℕ → ℝ} (ha : 0 ≤ A) (he : 0 ≤ e)
    (h : A / (m + 1 : ℝ) * ∑ i ∈ Finset.range m, (1 - e - v i) ≤ b) :
    A * (m / (m + 1 : ℝ) - mean m v) ≤ b + A * e := by
  have ratio : (m : ℝ) / (m + 1 : ℝ) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  have paid := mul_le_mul_of_nonneg_left ratio (mul_nonneg ha he)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  unfold mean
  simp only [div_eq_mul_inv] at h paid ⊢
  linarith only [paid, h]

private theorem side_mesh (ma : Measurable a) (ia : Integrable a μ) (na : ∀ x, 0 ≤ a x)
    (ms : MeasurableSet s) (mb : MeasurableSet B)
    (pe : 0 < ε) (nr : 0 ≤ ρ) (np : 0 ≤ p) (ha : 0 < A)
    (test : ArcTests (μ.restrict s) θ ε ρ p) (good : Fit θ q B ε) (m : ℕ) :
    ∃ v : ℕ → Option X, Admissible s B a A m v ∧
      A * (m / (m + 1 : ℝ) - mean m (fun i => value q (v i))) ≤
        p * (∫ x in s, a x ∂μ) + A * (5 * ε + ρ + p * μ.real (B ∩ s)) := by
  have fit : Fit θ q (B ∪ sᶜ) ε := fun x hx => good x fun h => hx (Or.inl h)
  obtain ⟨v, hv, pay⟩ := sample_mesh ma ia.integrableOn na pe nr np
    (by positivity : 0 ≤ A / (m + 1 : ℝ)) test fit m
  refine ⟨v, ?_, ?_⟩
  · intro i hi x eq
    obtain ⟨ok, cap⟩ := hv i hi x eq
    exact ⟨Classical.byContradiction fun h => ok (Or.inr h), fun h => ok (Or.inl h), cap⟩
  · rw [measureReal_restrict_apply (mb.union ms.compl), union_inter_distrib_right,
      compl_inter_self, union_empty] at pay
    refine rescale ha.le (by positivity) ?_
    simpa only [← sub_add_eq_sub_sub] using pay

/-- Finite form of (O22) in physical units. The missing last level
accounts for the factor m/(m+1). Neither error is multiplied by m. -/
theorem paired_mesh (ma : Measurable a) (ia : Integrable a μ) (na : ∀ x, 0 ≤ a x)
    (ms : MeasurableSet s) (mb : MeasurableSet B)
    (pe : 0 < ε) (nr : 0 ≤ ρ) (np : 0 ≤ p) (ha : 0 < A)
    (left : ArcTests (μ.restrict s) θ ε ρ p) (right : ArcTests (μ.restrict sᶜ) θ ε ρ p)
    (good : Fit θ q B ε) (m : ℕ) :
    ∃ l r : ℕ → Option X, Admissible s B a A m l ∧ Admissible sᶜ B a A m r ∧
      A * (2 * (m / (m + 1 : ℝ)) - mean m (fun i => value q (l i)) -
        mean m (fun i => value q (r i))) ≤
        p * (∫ x, a x ∂μ) + A * (2 * (5 * ε + ρ) + p * μ.real B) := by
  obtain ⟨l, hl, bl⟩ := side_mesh ma ia na ms mb pe nr np ha left good m
  obtain ⟨r, hr, br⟩ := side_mesh ma ia na ms.compl mb pe nr np ha right good m
  refine ⟨l, r, hl, hr, ?_⟩
  have bad : μ.real (B ∩ s) + μ.real (B ∩ sᶜ) = μ.real B := measureReal_inter_add_sdiff ms
  rw [← integral_add_compl ms ia, ← bad]
  linarith only [bl, br]

end SquarePacking.Deficiency.Sampling
