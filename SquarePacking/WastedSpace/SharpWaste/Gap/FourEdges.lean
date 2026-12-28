module

public import SquarePacking.WastedSpace.SharpWaste.Gap.RunError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Four changes along a translated pair of intervals
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

variable {h y B τ c : ℝ} {I J W : Set ℝ}

private def edges (I : Set ℝ) (h : ℝ) :=
  Ioo (sInf I - h) (sInf I) ∪ Ioo (sSup I - h) (sSup I)

private theorem edge_size (ph : 0 < h) (wide : h ≤ sSup I - sInf I) :
    volume (edges I h) = ENNReal.ofReal (2 * h) := by
  have dis : Disjoint (Ioo (sInf I - h) (sInf I)) (Ioo (sSup I - h) (sSup I)) := by
    exact disjoint_left.mpr fun _ u v => by linarith [u.2,v.1]
  rw [edges,measure_union dis measurableSet_Ioo,volume_Ioo,volume_Ioo,
    sub_sub_cancel,sub_sub_cancel,← ENNReal.ofReal_add ph.le ph.le,two_mul]

private theorem edge_flip (ci : OrdConnected I) (ni : I.Nonempty)
    (lo : BddBelow I) (up : BddAbove I) (wide : h ≤ sSup I - sInf I)
    {t : ℝ} (ht : t ∈ edges I h) :
    (t ∉ I ∧ t + h ∈ I) ∨ (t ∈ I ∧ t + h ∉ I) := by
  have interior : Ioo (sInf I) (sSup I) ⊆ I := by
    intro u hu
    obtain ⟨a,ha,l⟩ := exists_lt_of_csInf_lt ni hu.1
    obtain ⟨b,hb,r⟩ := exists_lt_of_lt_csSup ni hu.2
    exact ci.out ha hb ⟨l.le,r.le⟩
  rcases ht with f|f
  · exact .inl ⟨fun q => (not_lt.mpr (csInf_le lo q)) f.2,
      interior ⟨by linarith [f.1],by linarith [f.2]⟩⟩
  exact .inr ⟨interior ⟨by linarith [f.1],f.2⟩,
    fun q => by linarith [le_csSup up q,f.1]⟩

/-- Four disjoint open time intervals of length h. The endpoints of
the two original intervals need not belong to them. -/
theorem four_edges (ph : 0 < h) (buf : h ≤ B)
    (ci : OrdConnected I) (cj : OrdConnected J) (ni : I.Nonempty) (nj : J.Nonempty)
    {L : ℝ} (si : I ⊆ Icc 0 (y - B)) (sj : J ⊆ Icc (y + B) L)
    (wi : h ≤ sSup I - sInf I) (wj : h ≤ sSup J - sInf J) :
    ∃ U : Set ℝ, volume U = ENNReal.ofReal (4 * h) ∧ ∀ t ∈ U,
      (t ∉ I ∪ J ∧ t + h ∈ I ∪ J) ∨ (t ∈ I ∪ J ∧ t + h ∉ I ∪ J) := by
  have il := bddBelow_Icc.mono si
  have iu := bddAbove_Icc.mono si
  have jl := bddBelow_Icc.mono sj
  have ju := bddAbove_Icc.mono sj
  have left (t) (ht : t ∈ edges I h) : t + h ≤ y := by
    have top : sSup I ≤ y - B := csSup_le ni fun _ i => (si i).2
    rcases ht with u|u <;> linarith [u.2]
  have right (t) (ht : t ∈ edges J h) : y ≤ t := by
    have bot : y + B ≤ sInf J := le_csInf nj fun _ i => (sj i).1
    rcases ht with u|u <;> linarith [u.1]
  refine ⟨edges I h ∪ edges J h,?_,?_⟩
  · have dis := disjoint_left.mpr (show ∀ ⦃t⦄, t ∈ edges I h → t ∈ edges J h → False from
      fun t u v => by linarith [left t u,right t v])
    rw [measure_union dis (measurableSet_Ioo.union measurableSet_Ioo),
      edge_size ph wi,edge_size ph wj,← ENNReal.ofReal_add (by positivity) (by positivity)]
    ring_nf
  rintro t (ht|ht)
  · have a : t ∉ J := fun m => by linarith [left t ht,(sj m).1]
    have b : t + h ∉ J := fun m => by linarith [left t ht,(sj m).1]
    simpa only [mem_union,a,b,or_false] using edge_flip ci ni il iu wi ht
  have a : t ∉ I := fun m => by linarith [right t ht,(si m).2]
  have b : t + h ∉ I := fun m => by linarith [right t ht,(si m).2]
  simpa only [mem_union,a,b,false_or] using edge_flip cj nj jl ju wj ht

/-- Charge the time error twice, once for each endpoint of the flight. -/
theorem edge_difference (g : ℝ → ℝ) (mg : Measurable g) (nc : 0 ≤ c) (nt : 0 ≤ τ)
    (cw : volume W ≤ ENNReal.ofReal τ)
    (agree : ∀ t ∉ W, g t = (I ∪ J).indicator (fun _ => c) t)
    {U : Set ℝ} (size : volume U = ENNReal.ofReal (4 * h))
    (flip : ∀ t ∈ U, (t ∉ I ∪ J ∧ t + h ∈ I ∪ J) ∨ (t ∈ I ∪ J ∧ t + h ∉ I ∪ J)) :
    ENNReal.ofReal c * ENNReal.ofReal (4 * h - 2 * τ) ≤
      ∫⁻ t, ENNReal.ofReal |g (t+h) - g t| := by
  let V := {t | |g (t+h) - g t| = c}
  have mv : MeasurableSet V :=
    measurableSet_eq_fun (continuous_abs.measurable.comp
      ((mg.comp (measurable_id'.add_const h)).sub mg)) measurable_const
  have sub : U ⊆ V ∪ (W ∪ (fun t => t + h) ⁻¹' W) := by
    intro t ht
    by_cases a : t ∈ W
    · exact .inr (.inl a)
    by_cases b : t + h ∈ W
    · exact .inr (.inr b)
    left
    change |g (t+h) - g t| = c
    rw [agree t a,agree _ b]
    rcases flip t ht with ⟨u,v⟩|⟨u,v⟩
    · rw [indicator_of_notMem u,indicator_of_mem v,sub_zero,abs_of_nonneg nc]
    rw [indicator_of_mem u,indicator_of_notMem v,zero_sub,abs_neg,abs_of_nonneg nc]
  have step : ENNReal.ofReal (4 * h - 2 * τ) ≤ volume V := by
    rw [ENNReal.ofReal_sub _ (by positivity),tsub_le_iff_right,← size,two_mul,
      ENNReal.ofReal_add nt nt]
    apply (measure_mono sub).trans
    apply (measure_union_le _ _).trans
    apply add_le_add le_rfl
    exact (measure_union_le _ _).trans (add_le_add cw (by rwa [measure_preimage_add_right]))
  apply (mul_le_mul_right step (ENNReal.ofReal c)).trans
  rw [← setLIntegral_const]
  exact (setLIntegral_mono' mv fun _ ht => (congrArg ENNReal.ofReal (Eq.symm ht)).le).trans
    (setLIntegral_le_lintegral V _)

end SquarePacking.WastedSpace.SharpWaste.Gap
