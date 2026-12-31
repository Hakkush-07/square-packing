module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Return
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Area cost of the transverse derivative

Both the wall motion and the distortion at the displaced endpoint
are controlled by this integral.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging
open scoped Interval

variable {velField : Point → ℝ} {reading : TransportDirection → Point → ℝ}
variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    {Q : Tube tile δ velField reading} {R : Work} {ν : Measure ℝ}
    {χ ψ g : ℝ → ℝ} {K : ℝ}
variable {α : Type*} {S : Finset α} {T : α → Tube tile δ velField reading} {U : α → Work}
    {d : TransportDirection} {v : Point → ℝ} {A : ℝ}

theorem total_flux :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L δ : ℝ} (P : Packing (Fin n) L L),
    0 ≤ L → 0 < δ → δ ≤ Real.pi / 8 → ∀ d : TransportDirection,
      (∫⁻ t, lineFlux (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) t) ≤
        ENNReal.ofReal (C * P.waste) := by
  obtain ⟨C,hc,flow⟩ := packing_flow
  let a := (diskArea 10).toReal
  have na : 0 ≤ a := ENNReal.toReal_nonneg
  refine ⟨C * (1 + a),by positivity,?_⟩
  intro n L δ P hl hp hs d
  have vol := P.volume_pinwheelCompletion_uncovered hl
  have fin := vol.trans_ne ENNReal.ofReal_ne_top
  obtain ⟨it,wt⟩ := integral_wasteAt _ fin
  obtain ⟨cv,b,_⟩ := flow _ (P.pinwheelCompletion_disjoint hl hl) hp hs d
  let v := d.sectionVelocity (capVelocity P.pinwheelCompletion δ)
  have eq : (∫⁻ t, lineFlux v t) = ∫⁻ p, ENNReal.ofReal |transverseDerivative v p| := by
    rw [Measure.volume_eq_prod,lintegral_prod_symm _
      (continuous_transverseDerivative cv).abs.measurable.ennreal_ofReal.aemeasurable]
    rfl
  rw [eq]
  apply le_trans (lintegral_mono (fun p => ENNReal.ofReal_le_ofReal (b p)))
  have m : Integrable (fun p => C * wasteAt P.pinwheelCompletion (d.physical p)) :=
    ((physical_volume d).integrable_comp_of_integrable it).const_mul C
  have nw := P.waste_nonneg hl hl
  rw [← ofReal_integral_eq_lintegral_ofReal m (ae_of_all _ fun p =>
    mul_nonneg hc.le ENNReal.toReal_nonneg),integral_const_mul,integral_physical,wt,vol,
    ENNReal.toReal_ofReal nw,← mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hc.le) nw

theorem Pieces.field_cap (p : Pieces S T U d K) (nk : 0 ≤ K) (t x : ℝ) :
    field S T U t x ∈ Icc 0 K := by
  classical
  by_cases live : ∃ i ∈ S, t ∈ Icc (U i).first (U i).last ∧ x ∈ strip (T i) t
  · obtain ⟨i,hi,ht,hx⟩ := live
    rw [field,Finset.sum_eq_single_of_mem i hi,indicator_of_mem hx]
    · exact (p.data i hi).cap t
    intro j hj ne
    by_cases m : x ∈ strip (T j) t
    · by_cases a : t ∈ Icc (U j).first (U j).last
      · have ti := (p.data i hi).time ht
        have tj := (p.data j hj).time a
        exact (ne (p.parallel j i ((p.axis j hj).trans (p.axis i hi).symm) (x,t)
          ⟨tj.1,tj.2,m.1,m.2⟩ ⟨ti.1,ti.2,hx.1,hx.2⟩)).elim
      simp [trace,a]
    exact indicator_of_notMem m _
  have eq : field S T U t x = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    by_cases m : x ∈ strip (T i) t
    · have a : t ∉ Icc (U i).first (U i).last := fun h => live ⟨i,hi,h,m⟩
      simp [trace,a]
    exact indicator_of_notMem m _
  rw [eq]
  exact ⟨le_rfl,nk⟩

theorem Pieces.section_bound (p : Pieces S T U d K) (nk : 0 ≤ K)
    {D : ℝ} (nd : 0 ≤ D) (room : ∀ t, ∃ B : Set ℝ, volume B ≤ ENNReal.ofReal D ∧
      ∀ i ∈ S, trace (T i) (U i) t ≠ 0 → strip (T i) t ⊆ B) :
    SectionBound S T U (D * K) := by
  classical
  intro t
  obtain ⟨B,size,inside⟩ := room t
  let L := S.filter fun i => trace (T i) (U i) t ≠ 0
  let V i := strip (T i) t
  have mem {i} (h : i ∈ L) := (Finset.mem_filter.mp h).1
  have reg {i} (h : i ∈ L) {x} (m : x ∈ V i) : (x,t) ∈ (T i).region := by
    have u := (p.data i (mem h)).time (by
      by_contra bad
      exact (Finset.mem_filter.mp h).2 (indicator_of_notMem bad _))
    exact ⟨u.1,u.2,m.1,m.2⟩
  have dis : (L : Set α).PairwiseDisjoint V := fun i hi j hj ne =>
    Set.disjoint_left.mpr fun _ x y => ne (p.parallel i j
      ((p.axis i (mem hi)).trans (p.axis j (mem hj)).symm) _ (reg hi x) (reg hj y))
  have sub : ⋃ i ∈ L, V i ⊆ B :=
    iUnion₂_subset fun i hi => inside i (mem hi) (Finset.mem_filter.mp hi).2
  have len := (measure_mono sub).trans size
  rw [measure_biUnion_finset dis (fun _ _ => measurableSet_Ioo)] at len
  have width (i) (h : i ∈ L) : 0 ≤ (T i).width t :=
    sub_nonneg.mpr (((T i).F.strictMono_position t) (p.width i (mem h))).le
  have wd : (∑ i ∈ L, (T i).width t) ≤ D := by
    simp only [V,strip,Real.volume_Ioo] at len
    change (∑ i ∈ L, ENNReal.ofReal ((T i).width t)) ≤ ENNReal.ofReal D at len
    rw [← ENNReal.ofReal_sum_of_nonneg width] at len
    exact (ENNReal.ofReal_le_ofReal_iff nd).mp len
  rw [← Finset.sum_subset (show L ⊆ S from Finset.filter_subset ..) (by
    intro i hi out
    have z : trace (T i) (U i) t = 0 := by
      by_contra neq
      exact out (Finset.mem_filter.mpr ⟨hi,neq⟩)
    simp [sectionSignal,z])]
  apply le_trans _ (mul_le_mul_of_nonneg_right wd nk)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i h =>
    mul_le_mul_of_nonneg_left ((p.data i (mem h)).cap t).2 (width i h)
end SquarePacking.WastedSpace.SharpWaste.Spans
