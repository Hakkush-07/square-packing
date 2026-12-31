module

public import SquarePacking.SquareCovering.Sharp.Comparison
public import SquarePacking.WastedSpace.SharpWaste.RegularLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Entry data for the full phase and distortion of label intervals -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s r H R S B : ℝ}
  {d : TransportDirection} {v : Point → ℝ} {F : TransverseFlow v s} {D : ℝ → ℝ}

theorem TransportBound.covers (budget : TransportBound t L δ H d F r D) (hv : ContDiff ℝ 1 v)
    {x a t S R : ℝ} (ht : t ∈ Icc s r) (ns : 0 < S)
    (move : |F.position t x - a| + R + (∫ y in Icc (x - S) (x + S), D y) ≤ S) :
    Icc (a - R) (a + R) ⊆ F.position t '' Icc (x - S) (x + S) := by
  rw [section_image F]
  have left := (budget.width hv (by linarith : x - S ≤ x) ht).trans
    (setIntegral_mono_set budget.integrable.integrableOn (ae_of_all _ budget.nonneg)
      (Filter.Eventually.of_forall (Icc_subset_Icc le_rfl (by linarith : x ≤ x + S))))
  have right := (budget.width hv (by linarith : x ≤ x + S) ht).trans
    (setIntegral_mono_set budget.integrable.integrableOn (ae_of_all _ budget.nonneg)
      (Filter.Eventually.of_forall (Icc_subset_Icc (by linarith : x - S ≤ x) le_rfl)))
  exact Icc_subset_Icc (by linarith [(abs_le.mp left).1, le_abs_self (F.position t x - a)])
    (by linarith [(abs_le.mp right).1, neg_le_abs (F.position t x - a)])

/-- Keep the entry section free so that the same labels can be used for
other almost-everywhere statements about the exterior grid. -/
theorem entry_budget_ae (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hp : 0 < δ) (hd : δ ≤ 1 / 4) (ph : 0 < H) (hh : H ≤ δ / 4) (d : TransportDirection) :
    ∀ᵐ s : ℝ, s ≤ -2 → ∀ r ≥ s, ∀ F : TransverseFlow (d.sectionVelocity (speed t L δ)) s,
    ∃ D : ℝ → ℝ, TransportBound t L δ H d F r D ∧
      (∀ y ∈ Icc 0 L, D y ≤ H → fullPhase d (complete t L) (y, s) = 1) ∧
      (∫ y, D y) ≤ Classical.choose transport * (n - L ^ 2 : ℝ) := by
  filter_upwards [exterior_phases c hl opt d] with s entry
  intro start r sr F
  obtain ⟨_, _, flow⟩ := (Classical.choose_spec transport).2 c hl opt hp hd ph.le hh d
    (by linarith : s ≤ -1) sr
  obtain ⟨D, b, cost⟩ := flow F
  let G := {y : ℝ | y ∈ Icc 0 L → fullPhase d (complete t L) (y, s) = 1}
  have mg : MeasurableSet G := by
    have m := (measurable_fullPhase d (complete t L)).comp
      (measurable_id'.prodMk (measurable_const (a := s)))
    simp only [G, imp_iff_not_or]
    exact measurableSet_Icc.compl.union (measurableSet_eq_fun m measurable_const)
  have eg : ∀ᵐ y ∂volume, y ∈ G := by
    filter_upwards [entry] with y hy
    intro hit
    rw [hy.1 start]
    cases d <;> simp [entering, not_lt.mpr hit.1, not_lt.mpr hit.2]
  let A := G.piecewise D (fun y => D y + 2)
  have eq : A =ᵐ[volume] D := eg.mono (fun y hy => piecewise_eq_of_mem _ _ _ hy)
  have le (y) : D y ≤ A y := by
    by_cases e : y ∈ G <;> simp [A, e]
  refine ⟨A, ⟨b.measurable.piecewise mg (b.measurable.add_const _),
    b.integrable.congr eq.symm, fun y => (b.nonneg y).trans (le y),
    fun y => (b.mass y).trans (le y), fun y u hu => (b.jac y u hu).trans (le y),
    fun y u hu => ⟨(b.angle y u hu).1.trans (le y), (b.angle y u hu).2.trans (le y)⟩,
    fun y hy a ha z hz => (b.phase y ((le y).trans hy) a ha z hz).trans (le y)⟩,
    ?_, (integral_congr_ae eq).trans_le cost⟩
  intro y hit hy
  by_cases e : y ∈ G
  · exact e hit
  simp only [A, piecewise_eq_of_notMem _ _ _ e] at hy
  linarith [b.nonneg y]

/-- Select an initial section before a prescribed time. The null exceptional set
of entry labels is absorbed into the same integrable cost. -/
theorem entry_budget (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hp : 0 < δ) (hd : δ ≤ 1 / 4) (ph : 0 < H) (hh : H ≤ δ / 4)
    (d : TransportDirection) (l r : ℝ) (lr : l ≤ r) :
    ∃ s ≤ l, ∃ (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s) (D : ℝ → ℝ),
      TransportBound t L δ H d F r D ∧
      (∀ y ∈ Icc 0 L, D y ≤ H → fullPhase d (complete t L) (y, s) = 1) ∧
      (∫ y, D y) ≤ Classical.choose transport * (n - L ^ 2 : ℝ) := by
  obtain ⟨s, lt, entry⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    ((isOpen_Iio.measure_pos volume
      (Set.nonempty_Iio : (Iio (min l (-2))).Nonempty)).ne')
    (ae_restrict_of_ae (entry_budget_ae c hl opt hp hd ph hh d))
  change s < min l (-2) at lt
  have start : s ≤ -2 := le_trans lt.le (min_le_right ..)
  have sl : s ≤ l := le_trans lt.le (min_le_left ..)
  obtain ⟨_, ⟨F⟩, _⟩ := (Classical.choose_spec transport).2 c hl opt hp hd ph.le hh d
    (by linarith : s ≤ -1) (sl.trans lr)
  exact ⟨s, sl, F, entry start r (sl.trans lr) F⟩

end SquarePacking.SquareCovering.Sharp
