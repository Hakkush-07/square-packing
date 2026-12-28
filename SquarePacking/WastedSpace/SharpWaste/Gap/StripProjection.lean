module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ProjectedLabels
import Mathlib.Tactic.Linarith

/-! # One distortion charge for enlarged moving strips -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

variable {v : Point → ℝ} {s : ℝ} (F : TransverseFlow v s)

def strips {ι : Type} (S : Finset ι) (a b : ι → ℝ) (B : ℝ) : Set Point :=
  {z | ∃ i ∈ S, F.position z.2 (a i) - B ≤ z.1 ∧ z.1 ≤ F.position z.2 (b i) + B}

def stripCost {v : Point → ℝ} {ι : Type} (S : Finset ι) (a b : ι → ℝ) (B : ℝ) :=
  (∑ i ∈ S, ENNReal.ofReal (b i - a i)) +
    ((S.card * (2 : ℝ≥0∞)) * ENNReal.ofReal B + ∫⁻ u, lineFlux v u)

/-- The time of the worst extension can differ for every side of every
strip. All endpoints share one charge for the distortion of the flow. -/
theorem project_strips (hv : ContDiff ℝ 1 v) {l r : ℝ} (lr : l ≤ r)
    {ι : Type} (S : Finset ι) (a b : ι → ℝ) (B : ℝ) :
    ∃ X : Set ℝ, MeasurableSet X ∧ volume X ≤ stripCost (v := v) S a b B ∧
      ∀ t ∈ Icc l r, ∀ y, (F.position t y,t) ∈ strips F S a b B → y ∈ X := by
  classical
  have cf : Continuous F.label := continuous_iff_continuousAt.mpr fun p =>
    (F.hasFDerivAt_label hv p).continuousAt
  let L := fun i t => F.label (F.position t (a i) - B,t)
  let R := fun i t => F.label (F.position t (b i) + B,t)
  have cl (i) : Continuous (L i) :=
    cf.comp (((F.continuous_trajectory _).sub continuous_const).prodMk continuous_id)
  have cr (i) : Continuous (R i) :=
    cf.comp (((F.continuous_trajectory _).add continuous_const).prodMk continuous_id)
  choose u _ lo using fun i =>
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr lr) (cl i).continuousOn
  choose w _ hi using fun i =>
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr lr) (cr i).continuousOn
  let T : Finset (ι × Bool) := S ×ˢ Finset.univ
  let time : ι × Bool → ℝ := fun (i,j) => if j then w i else u i
  let start : ι × Bool → ℝ := fun (i,j) =>
    if j then F.position (w i) (b i) else F.position (u i) (a i) - B
  let I := fun i => Icc (start i) (start i + B)
  let X := ⋃ i ∈ S, Icc (a i) (b i)
  let Y := ⋃ i ∈ T, F.position (time i) ⁻¹' I i
  have mx : MeasurableSet X := S.finite_toSet.measurableSet_biUnion fun i _ => measurableSet_Icc
  have my : MeasurableSet Y := T.finite_toSet.measurableSet_biUnion fun i _ =>
    measurableSet_Icc.preimage
      (F.continuous_position.comp (continuous_const.prodMk continuous_id')).measurable
  refine ⟨X ∪ Y,mx.union my,?_,?_⟩
  · apply (measure_union_le X Y).trans
    apply add_le_add
    · apply (measure_biUnion_finset_le ..).trans
      exact Finset.sum_le_sum fun _ _ => volume_Icc.le
    apply (section_union F hv T time I (fun _ => measurableSet_Icc)).trans
    apply add_le_add _ le_rfl
    simp only [I,volume_Icc,add_sub_cancel_left,Finset.sum_const,nsmul_eq_mul,T,
      Finset.card_product,Finset.card_univ,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    exact le_rfl
  have at_time (t y) : F.position t (F.label (y,t)) = y := F.position_label (y,t)
  intro t ht y hy
  obtain ⟨i,mem,left,right⟩ := hy
  change F.position t (a i) - B ≤ F.position t y at left
  change F.position t y ≤ F.position t (b i) + B at right
  rcases le_total y (a i) with h|h
  · have le : L i t ≤ y := by
      apply (F.strictMono_position t).le_iff_le.mp
      simpa only [L,at_time] using left
    have le' := (F.strictMono_position (u i)).monotone ((lo i ht).trans le)
    simp only [L,at_time] at le'
    refine Or.inr (mem_iUnion₂.mpr ⟨(i,false),Finset.mem_product.mpr ⟨mem,Finset.mem_univ _⟩,?_⟩)
    change F.position (u i) (a i) - B ≤ F.position (u i) y ∧
      F.position (u i) y ≤ F.position (u i) (a i) - B + B
    rw [sub_add_cancel]
    exact ⟨le',(F.strictMono_position _).monotone h⟩
  rcases le_total y (b i) with k|k
  · exact Or.inl (mem_iUnion₂.mpr ⟨i,mem,h,k⟩)
  have le : y ≤ R i t := by
    apply (F.strictMono_position t).le_iff_le.mp
    simpa only [R,at_time] using right
  have le' := (F.strictMono_position (w i)).monotone (le.trans (hi i ht))
  simp only [R,at_time] at le'
  exact Or.inr (mem_iUnion₂.mpr ⟨(i,true),Finset.mem_product.mpr ⟨mem,Finset.mem_univ _⟩,
    (F.strictMono_position (w i)).monotone k,le'⟩)

end SquarePacking.WastedSpace.SharpWaste.Gap
