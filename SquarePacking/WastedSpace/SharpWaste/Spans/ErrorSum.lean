module

public import SquarePacking.WastedSpace.SharpWaste.Spans.RowLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Total interpolation and row charges

Pass to the open moving windows in the plane. Both time boundaries
and moving side walls have zero area, even at simultaneous resets.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

variable {ι : Type} {tile : ι → UnitSquare} {δ ρ η κ B H C : ℝ}
    {Q : Tube tile δ} {R : Work}

theorem open_budget_of_le (time : Q.l ≤ Q.r)
    (i : Integrable (windowDensity tile) volume) :
    Q.budget = ∫ p in Q.region, windowDensity tile (Q.d.physical p) := by
  let w := windowDensity tile ∘ Q.d.physical
  have iw : Integrable w volume := (physical_volume Q.d).integrable_comp_of_integrable i
  have ir := iw.indicator Q.measurable
  change Restart.swept Q.F w Q.a Q.b Q.l Q.r = ∫ p in Q.region, w p
  rw [Restart.swept,intervalIntegral.integral_of_le time,
    ← integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioo,
    ← integral_indicator Q.measurable]
  rw [Measure.volume_eq_prod] at ir ⊢
  rw [integral_prod_symm _ ir,← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  by_cases ht : t ∈ Ioo Q.l Q.r
  · rw [indicator_of_mem ht,integral_Icc_eq_integral_Ioo,← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Tube.region,workingRegion,indicator,mem_ofPred_eq,ht.1,ht.2,true_and,mem_Ioo]
  rw [indicator_of_notMem ht]
  have out (y : ℝ) : (y,t) ∉ Q.region := fun h => ht ⟨h.1,h.2.1⟩
  simp only [indicator_of_notMem (out _),integral_zero]

theorem open_budget (data : Q.Basic)
    (i : Integrable (windowDensity tile) volume) :
    Q.budget = ∫ p in Q.region, windowDensity tile (Q.d.physical p) :=
  open_budget_of_le (by linarith [data.time]) i

variable {n : ℕ} {L : ℝ} {P : Packing (Fin n) L L} {α : Type}
    {T : α → Tube P.pinwheelCompletion δ} {S : Finset α} {d : TransportDirection}

theorem sum_budgets_of_le (hl : 0 ≤ L) (par : Parallel T) (axis : ∀ i ∈ S, (T i).d = d)
    (time : ∀ i ∈ S, (T i).l ≤ (T i).r) :
    (∑ i ∈ S, (T i).budget) ≤ (diskArea 200).toReal * P.waste := by
  obtain ⟨iw,mass⟩ := window_density_mass P hl
  let w := fun p => windowDensity P.pinwheelCompletion (d.physical p)
  have it : Integrable w volume := (physical_volume d).integrable_comp_of_integrable iw
  have apart : (S : Set α).PairwiseDisjoint (fun i => (T i).region) := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun p h g => ne (par i j ((axis i hi).trans (axis j hj).symm) p h g)
  have total : (∫ p, w p) = (diskArea 200).toReal * P.waste :=
    (integral_physical d _).trans mass
  rw [← total]
  calc
    _ = ∑ i ∈ S, ∫ p in (T i).region, w p := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [open_budget_of_le (time i hi) iw,axis i hi]
    _ ≤ _ := by
      rw [← integral_biUnion_finset S (s := fun i => (T i).region)
        (fun i _ => (T i).measurable) apart (fun _ _ => it.integrableOn)]
      exact setIntegral_le_integral it (ae_of_all _ fun _ => ENNReal.toReal_nonneg)

theorem sum_budgets (hl : 0 ≤ L) (par : Parallel T) (axis : ∀ i ∈ S, (T i).d = d)
    (basic : ∀ i ∈ S, (T i).Basic) :
    (∑ i ∈ S, (T i).budget) ≤ (diskArea 200).toReal * P.waste :=
  sum_budgets_of_le hl par axis (fun i hi => by linarith [(basic i hi).time])

def patchBill (Q : Tube tile δ) (R : Work) :=
  ∫ t in Icc R.first R.last, Q.M * patchError Q R t

def rowBill (Q : Tube tile δ) (R : Work) (C : ℝ) :=
  ∫ t in Icc R.first R.last, rowCost Q C t

theorem sum_bills :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
    ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 →
    ∀ {α : Type} {T : α → Tube P.pinwheelCompletion δ} {S : Finset α}
      {R : α → Work} {d : TransportDirection} {ρ η κ : ℝ},
    Parallel T → (∀ i ∈ S, (T i).d = d) →
    (∀ i ∈ S, ∃ B H, (T i).Ready (R i) ρ η κ B H) →
    (∑ i ∈ S, patchBill (T i) (R i)) ≤ C * ((diskArea 200).toReal * P.waste) ∧
    (∑ i ∈ S, rowBill (T i) (R i) C) ≤ C * ((diskArea 200).toReal * P.waste) := by
  obtain ⟨C,pc,grad⟩ := directional_gradients
  refine ⟨C,pc,?_⟩
  intro n L P hl δ hp hs α T S R d ρ η κ par axis ready
  have hd := P.pinwheelCompletion_disjoint hl hl
  have costs := sum_budgets hl par axis (fun i hi => by
    obtain ⟨_,_,a⟩ := ready i hi
    exact a.toBasic)
  have b := mul_le_mul_of_nonneg_left costs pc.le
  rw [Finset.mul_sum] at b
  constructor <;> refine le_trans (Finset.sum_le_sum ?_) b <;> intro i hi <;>
    obtain ⟨_,_,data⟩ := ready i hi
  · exact patch_total data hd hp hs pc.le (grad _ hd hp hs _)
  exact row_total data pc.le

end SquarePacking.WastedSpace.SharpWaste.Spans
