module

public import SquarePacking.SquareCovering.Sharp.ShortSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing covering density over disjoint moving strips -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s a b l r C W u y σ : ℝ}
    {d : TransportDirection} {F : TransverseFlow (d.sectionVelocity (speed t L δ)) s}

open Rigidity.Current

variable {v w : Point → ℝ} {G : TransverseFlow v s}

theorem region_measurable : MeasurableSet (workingRegion G a b l r) :=
  (measurableSet_lt measurable_const measurable_snd).inter
    ((measurableSet_lt measurable_snd measurable_const).inter
      ((measurableSet_lt ((G.continuous_trajectory a).measurable.comp measurable_snd)
        measurable_fst).inter (measurableSet_lt measurable_fst
          ((G.continuous_trajectory b).measurable.comp measurable_snd))))

theorem region_integral (time : l ≤ r) (iw : Integrable w volume) :
    swept G w a b l r = ∫ p in workingRegion G a b l r, w p := by
  have ms : MeasurableSet (workingRegion G a b l r) := region_measurable
  have ir := iw.indicator ms
  rw [swept, intervalIntegral.integral_of_le time,
    ← integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioo, ← integral_indicator ms]
  rw [Measure.volume_eq_prod] at ir ⊢
  rw [integral_prod_symm _ ir, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  by_cases ht : u ∈ Ioo l r
  · rw [indicator_of_mem ht, integral_Icc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [workingRegion, indicator, mem_ofPred_eq, ht.1, ht.2, true_and, mem_Ioo]
  rw [indicator_of_notMem ht]
  have out (y : ℝ) : (y, u) ∉ workingRegion G a b l r := fun h => ht ⟨h.1, h.2.1⟩
  simp only [indicator_of_notMem (out _), integral_zero]

theorem sum_regions {ι : Type} [Fintype ι] (c : Covers t (rect L L)) (hl : 0 ≤ L)
    {a b l r : ι → ℝ} (time : ∀ i, l i ≤ r i)
    (apart : ∀ i j, ∀ x u, x ∈ Ioo (a i) (b i) → u ∈ Ioo (l i) (r i) →
      x ∈ Ioo (a j) (b j) → u ∈ Ioo (l j) (r j) → i = j) :
    (∑ i, swept F (density t L 200 ∘ d.physical) (a i) (b i) (l i) (r i)) ≤
      (diskArea 200).toReal * (n - L ^ 2 : ℝ) := by
  obtain ⟨ii, mass⟩ := density_integral c hl 200
  let w := density t L 200 ∘ d.physical
  have iw : Integrable w volume := (physical_preserves d).integrable_comp_of_integrable ii
  let H i := workingRegion F (a i) (b i) (l i) (r i)
  have dis : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint H := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    rintro ⟨y, u⟩ hi hj
    obtain ⟨x, rfl⟩ := (F.sectionEquiv u).surjective y
    have label (k) (h : (F.sectionEquiv u x, u) ∈ H k) : x ∈ Ioo (a k) (b k) :=
      ⟨(F.sectionEquiv u).lt_iff_lt.mp h.2.2.1, (F.sectionEquiv u).lt_iff_lt.mp h.2.2.2⟩
    exact ne (apart i j x u (label _ hi) ⟨hi.1, hi.2.1⟩ (label _ hj) ⟨hj.1, hj.2.1⟩)
  have total : (∫ p, w p) = (diskArea 200).toReal * (n - L ^ 2 : ℝ) :=
    ((physical_preserves d).integral_comp (physical_emb d) _).trans mass
  rw [← total]
  calc
    _ = ∑ i, ∫ p in H i, w p := Finset.sum_congr rfl fun i _ => region_integral (time i) iw
    _ ≤ _ := by
      rw [← integral_biUnion_finset Finset.univ (s := H)
        (fun _ _ => region_measurable) dis (fun _ _ => iw.integrableOn)]
      exact setIntegral_le_integral iw (ae_of_all _ fun _ => ENNReal.toReal_nonneg)

end SquarePacking.SquareCovering.Sharp
