module

public import SquarePacking.WastedSpace.TailProfiles.Separated
import Mathlib.Tactic.Linarith

/-! # Projection costs for a separated family of angle bands -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.TailProfiles

open MeasureTheory

variable {S : Finset ℝ} {L : ℝ} {n : ℕ}

/-- The scaled indicator for one coordinate line. -/
def mark (s x : ℝ) := if s ^ 2 ≤ 8 * x then s ^ 2 else 0

theorem mark_nonneg (s x : ℝ) : 0 ≤ mark s x := by unfold mark; split <;> positivity

theorem mark_sum (sep : Separated S) (pos : ∀ s ∈ S, 0 < s) {x : ℝ} (hx : 0 ≤ x) :
    ∑ s ∈ S, mark s x ≤ 10 * (8 * x) := by
  unfold mark
  rw [← Finset.sum_filter]
  apply geometric (sep.subset (Finset.filter_subset ..)) (by positivity)
    (fun _ hs => (Finset.mem_filter.mp hs).2)
  intro a ha b _ h
  left
  have ap := pos a (Finset.mem_filter.mp ha).1
  linarith only [pow_le_pow_left₀ (by positivity) h 2, sq_nonneg a]

private theorem integrated {f : ℝ → ℝ} (nn : ∀ x, 0 ≤ f x) (meas : Measurable f)
    (int : Integrable f) (sep : Separated S) (pos : ∀ s ∈ S, 0 < s) :
    ∑ s ∈ S, (∫ x, mark s (f x)) ≤ 80 * ∫ x, f x := by
  have ok (s : ℝ) : Integrable (fun x => mark s (f x)) := by
    apply (int.const_mul 8).mono'
    · exact (Measurable.ite (measurableSet_le measurable_const (measurable_const.mul meas))
        measurable_const measurable_const).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mark_nonneg ..)]
    unfold mark
    split
    · assumption
    · exact mul_nonneg (by norm_num) (nn x)
  rw [← integral_finsetSum _ (fun s _ => ok s), ← integral_const_mul]
  apply integral_mono (integrable_finsetSum _ (fun s _ => ok s)) (int.const_mul 80)
  intro x
  exact (mark_sum sep pos (nn x)).trans (by linarith)

def projection (P : Packing (Fin n) L L) (s : ℝ) :=
  (∫ x, mark s (lineInclination P.pinwheelCompletion Prod.fst x)) +
    (∫ y, mark s (lineInclination P.pinwheelCompletion Prod.snd y))

theorem projection_nonneg (P : Packing (Fin n) L L) (s : ℝ) : 0 ≤ projection P s :=
  add_nonneg (integral_nonneg (fun _ => mark_nonneg ..)) (integral_nonneg (fun _ => mark_nonneg ..))

/-- The projection contribution at scale s is charged to lines carrying
inclinations at least s²/8. Each line pays a geometric sum. -/
theorem projections :
    ∃ B ≥ (0 : ℝ), ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ S : Finset ℝ, Separated S → (∀ s ∈ S, 0 < s) →
        ∑ s ∈ S, projection P s ≤ B * P.waste := by
  obtain ⟨C, hc, lines⟩ := exists_lineInclination_budget.{0}
  refine ⟨80 * C, by positivity, ?_⟩
  intro L n P hl S sep pos
  have hd := P.pinwheelCompletion_disjoint hl hl
  have vol := P.volume_pinwheelCompletion_uncovered hl
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top vol.le
  obtain ⟨ix, iy, ib⟩ := lines _ _ hd _ (isCompact_Icc.prod isCompact_Icc)
    P.pinwheelCompletion_tilted fin
  rw [vol, ENNReal.toReal_ofReal (P.waste_nonneg hl hl)] at ib
  unfold projection
  rw [Finset.sum_add_distrib, mul_assoc]
  have h := add_le_add
    (integrated (lineInclination_nonneg _ _)
      (measurable_lineInclination _ hd continuous_fst) ix sep pos)
    (integrated (lineInclination_nonneg _ _)
      (measurable_lineInclination _ hd continuous_snd) iy sep pos)
  rw [← mul_add] at h
  exact h.trans (mul_le_mul_of_nonneg_left ib (by norm_num))

end SquarePacking.WastedSpace.TailProfiles
