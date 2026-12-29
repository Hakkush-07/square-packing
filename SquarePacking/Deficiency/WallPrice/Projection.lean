module

public import SquarePacking.Deficiency.WallPrice.Rectangles
public import SquarePacking.Deficiency.WallPrice.Fatou
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Projection from finitely many strips to a common height coordinate

The same density is restricted to disjoint physical strips before
rescaling. The full mass therefore only charges their union. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPrice

open WastedSpace.SharpWaste

variable {α : Type} {I : Finset α} {S : α → Set ℝ} {a : α → ℝ} {R : ℝ}
    {v : ℝ → ℝ≥0∞}

def project (v : ℝ → ℝ≥0∞) (I : Finset α) (S : α → Set ℝ) (a : α → ℝ) (R : ℝ) :=
  ∑ i ∈ I, Measure.map (fun z => (z - a i) / R) ((volume.restrict (S i)).withDensity v)

theorem project_apply {B : Set ℝ} (mb : MeasurableSet B) :
    project v I S a R B =
      ∑ i ∈ I, ∫⁻ z in ((fun z => (z - a i) / R) ⁻¹' B) ∩ S i, v z := by
  unfold project
  rw [sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have m : Measurable (fun z => (z - a i) / R) := (measurable_id'.sub_const _).div_const _
  rw [Measure.map_apply m mb,withDensity_apply _ (m mb),Measure.restrict_restrict (m mb)]

theorem project_total (disj : (I : Set α).PairwiseDisjoint S)
    (ms : ∀ i ∈ I, MeasurableSet (S i)) (v : ℝ → ℝ≥0∞) (a : α → ℝ) (R : ℝ) :
    project v I S a R univ = ∫⁻ z in ⋃ i ∈ I, S i, v z := by
  rw [project_apply MeasurableSet.univ,lintegral_biUnion_finset disj ms]
  simp only [preimage_univ,univ_inter]

def interval (a R h r : ℝ) := Icc (a + R * (r - h / 2)) (a + R * (r + h / 2))

theorem project_interval (pr : 0 < R) {h r : ℝ}
    (inside : ∀ i ∈ I, interval (a i) R h r ⊆ S i) :
    project v I S a R (Icc (r - h / 2) (r + h / 2)) =
      ∑ i ∈ I, ∫⁻ z in interval (a i) R h r, v z := by
  rw [project_apply measurableSet_Icc]
  apply Finset.sum_congr rfl
  intro i hi
  have eq : (fun z => (z - a i) / R) ⁻¹' Icc (r - h / 2) (r + h / 2) =
      interval (a i) R h r := by
    ext z
    simp only [mem_preimage,mem_Icc,le_div_iff₀ pr,div_le_iff₀ pr,interval]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  rw [eq,inter_eq_self_of_subset_left (inside i hi)]

theorem interval_length {h : ℝ} (pr : 0 < R) (a r : ℝ) :
    volume (interval a R h r) = ENNReal.ofReal R * ENNReal.ofReal h := by
  rw [interval,Real.volume_Icc,← ENNReal.ofReal_mul pr.le]
  exact congrArg ENNReal.ofReal (by ring)

/-- The column sum and the area terms can use the same projection.
Only the outer interval needs to be common to every span. -/
theorem density_rectangle {ι : Type} {tile : ι → UnitSquare} {δ W μ : ℝ} {J : Finset ℤ}
    (Q : ↥J → WastedSpace.SharpWaste.Charging.Tube tile δ)
    (T : ↥J → WastedSpace.SharpWaste.Charging.Work)
    {q w : Point → ℝ≥0∞} (mq : Measurable q) (mw : Measurable w)
    (A B C : ℝ≥0∞) (Z : Set ℝ) :
    let cost := fun y t => ∫⁻ z in Z, density Q T W μ q w A B C y t z
    ∀ y x t, y ≤ x → x ≤ t → cost y x + cost x t = cost y t := by
  intro cost y x t yx xt
  unfold cost
  rw [← lintegral_add_left (density_measurable Q T mq mw)]
  exact lintegral_congr fun z => density_add Q T yx xt z

end SquarePacking.Deficiency.WallPrice
