module

public import SquarePacking.WastedSpace.SharpWaste.Spans.ShortComparison
public import SquarePacking.WastedSpace.SharpWaste.Spans.FlowCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The error density on a restarted strip

Its integral is exactly the width-weighted charge already paid
by the family. Strip walls have zero area.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

variable {ι : Type} {tile : ι → UnitSquare} {δ ρ η κ B H C : ℝ}
    {Q : Tube tile δ} {R : Work}

def stripError (Q : Tube tile δ) (R : Work) (C : ℝ) (z : Point) :=
  (Icc R.first R.last).indicator
    (fun t => (strip Q t).indicator (fun _ => ENNReal.ofReal (profileError Q R C t)) z.1) z.2

theorem strip_error_at {z : Point} (ht : z.2 ∈ Icc R.first R.last)
    (hx : z.1 ∈ strip Q z.2) :
    stripError Q R C z = ENNReal.ofReal (profileError Q R C z.2) := by
  rw [stripError,indicator_of_mem ht,indicator_of_mem hx]

theorem strip_error (data : Q.Ready R ρ η κ B H)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (nc : 0 ≤ C) :
    Measurable (stripError Q R C) ∧ 0 ≤ areaError Q R C ∧
      (∫⁻ z, stripError Q R C z) = ENNReal.ofReal (areaError Q R C) := by
  have cp : Continuous (profileError Q R C) :=
    (continuous_const.mul (row_cont data.toBasic C)).add (continuous_patch_error data hd hp)
  have ms : MeasurableSet {z : Point | z.1 ∈ strip Q z.2} :=
    (measurableSet_lt ((Q.F.continuous_trajectory _).measurable.comp measurable_snd)
      measurable_fst).inter (measurableSet_lt measurable_fst
        ((Q.F.continuous_trajectory _).measurable.comp measurable_snd))
  have m : Measurable (stripError Q R C) := by
    have mt : MeasurableSet {z : Point | z.2 ∈ Icc R.first R.last} :=
      measurable_snd measurableSet_Icc
    exact (((cp.measurable.comp measurable_snd).ennreal_ofReal).indicator ms).indicator mt
  have cw : Continuous Q.width :=
    (Q.F.continuous_trajectory Q.b).sub (Q.F.continuous_trajectory Q.a)
  have nw (t) : 0 ≤ Q.width t :=
    sub_nonneg.mpr ((Q.F.strictMono_position t).monotone data.order)
  have nn (t) : 0 ≤ Q.width t * profileError Q R C t :=
    mul_nonneg (nw _) (add_nonneg (mul_nonneg (by norm_num) (row_nn Q nc t)) (abs_nonneg _))
  have ci : Continuous (fun t => Q.width t * profileError Q R C t) := cw.mul cp
  refine ⟨m,integral_nonneg nn,?_⟩
  rw [Measure.volume_eq_prod,lintegral_prod_symm _ m.aemeasurable,areaError,
    ofReal_integral_eq_lintegral_ofReal ci.integrableOn_Icc (ae_of_all _ nn),
    ← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ Icc R.first R.last
  · simp only [stripError,strip,indicator_of_mem ht,lintegral_indicator measurableSet_Ioo,
      setLIntegral_const,Real.volume_Ioo,ENNReal.ofReal_mul (nw t)]
    rw [mul_comm]
    rfl
  simp [stripError,ht]

theorem wall_null {v : ℝ → ℝ} (m : Measurable v) :
    MeasurableSet {z : Point | z.1 = v z.2} ∧ volume {z : Point | z.1 = v z.2} = 0 := by
  have h : MeasurableSet {z : Point | z.1 = v z.2} :=
    measurableSet_eq_fun measurable_fst (m.comp measurable_snd)
  refine ⟨h,?_⟩
  rw [Measure.volume_eq_prod,Measure.prod_apply_symm h]
  change (∫⁻ t, volume ({v t} : Set ℝ)) = 0
  simp

variable {ι' : Type} (T : ι' → Tube tile δ) (U : ι' → Work)

theorem open_strips [Countable ι'] :
    ∃ X : Set Point, MeasurableSet X ∧ volume X = 0 ∧
      ∀ z ∉ X, ∀ i, z.1 ∈ closedStrip (T i) z.2 → z.1 ∈ strip (T i) z.2 := by
  let left (i : ι') := {z : Point | z.1 = (T i).F.position z.2 (T i).a}
  let right (i : ι') := {z : Point | z.1 = (T i).F.position z.2 (T i).b}
  have a (i) : MeasurableSet (left i) ∧ volume (left i) = 0 :=
    wall_null ((T i).F.continuous_trajectory _).measurable
  have b (i) : MeasurableSet (right i) ∧ volume (right i) = 0 :=
    wall_null ((T i).F.continuous_trajectory _).measurable
  refine ⟨⋃ i, left i ∪ right i,MeasurableSet.iUnion (fun i => (a i).1.union (b i).1),
    measure_iUnion_null (fun i => measure_union_null (a i).2 (b i).2),?_⟩
  intro z hz i h
  have out : z ∉ left i ∪ right i := fun m => hz (mem_iUnion.mpr ⟨i,m⟩)
  exact ⟨lt_of_le_of_ne h.1 (fun e => out (.inl e.symm)),
    lt_of_le_of_ne h.2 (fun e => out (.inr e))⟩

variable [Fintype ι']

def stripSum (C : ℝ) (z : Point) := ∑ i, stripError (T i) (U i) C z

theorem strip_sum (ready : ∀ i, ∃ b a, (T i).Ready (U i) ρ η κ b a)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (nc : 0 ≤ C) :
    Measurable (stripSum T U C) ∧
      (∫⁻ z, stripSum T U C z) = ENNReal.ofReal (∑ i, areaError (T i) (U i) C) := by
  have all (i) := strip_error (ready i).choose_spec.choose_spec hd hp nc
  have m (i) (_ : i ∈ Finset.univ) := (all i).1
  refine ⟨Finset.measurable_fun_sum _ m,?_⟩
  unfold stripSum
  rw [lintegral_finsetSum _ m,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => (all i).2.1)]
  exact Finset.sum_congr rfl fun i _ => (all i).2.2

theorem strip_le (i : ι') {z : Point} (ht : z.2 ∈ Icc (U i).first (U i).last)
    (hx : z.1 ∈ strip (T i) z.2) :
    ENNReal.ofReal (profileError (T i) (U i) C z.2) ≤ stripSum T U C z := by
  rw [← strip_error_at ht hx]
  exact Finset.single_le_sum (f := fun j => stripError (T j) (U j) C z)
    (fun _ _ => zero_le) (Finset.mem_univ i)
end SquarePacking.WastedSpace.SharpWaste.Spans
