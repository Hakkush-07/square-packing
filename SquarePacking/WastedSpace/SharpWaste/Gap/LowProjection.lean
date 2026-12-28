module

public import SquarePacking.WastedSpace.SharpWaste.Gap.RunBudget
public import SquarePacking.WastedSpace.SharpWaste.Gap.CellProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The low variation carried by projected cells
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

open Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool}
    {p q σ S η : ℝ}

def lowBill (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) (i : ↥(f j).grid) :=
  ENNReal.ofReal (x ^ 2) * lowVariation ((f j).large i) (R ⟨j, .inl i⟩) (1 / x ^ 7)

/-- The cost includes the entire low variation of each selected cell,
even if it is met during only one small part of a trajectory. -/
private theorem low_of_density (budget : RunBudget f R p q S σ η)
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ π / 8) (px : 0 < x)
    {c : ℝ → ℝ} (pay : Pays (windows f) R (long f) (1 / x ^ 7) (axis j) x c)
    (i : ↥(f j).grid) :
    lowBill f R j i ≤ ENNReal.ofReal (2 / x ^ 12) *
      ∫⁻ y in labels (x ^ 2) i, ENNReal.ofReal (c y) := by
  let Q := (f j).large i
  let U := R ⟨j, .inl i⟩
  let V := lowVariation Q U (1 / x ^ 7)
  have info := (f j).retained.tube i
  obtain ⟨start,stop,adj,⟨⟨e,k,ready⟩,fin,_⟩,_⟩ := budget
  obtain ⟨B,H,good⟩ := ready ⟨j, .inl i⟩
  change Q.Ready U ρ e k B H at good
  have chosen : Adjusted Q U := adj ⟨j, .inl i⟩
  have low := chosen.1.2
  have hi := chosen.2.1
  have small : U.first ≤ -2 := by
    have eq : Q.l = s := info.start
    linarith only [low,start,eq]
  have big : L + 2 ≤ U.last := by
    have eq : Q.r = r := info.stop
    linarith only [hi,stop,eq]
  have finite : eVariationOn (Q.value U) (Icc U.first U.last) ≠ ∞ := by
    intro eq
    have ft : Q.total U ≠ ∞ := fin ⟨j, .inl i⟩
    apply ft
    rw [Tube.total,variation,eq,ENNReal.mul_top (ENNReal.ofReal_pos.mpr good.weight.pos).ne']
  rw [← Tube.long_split hl hp hs good.toBasic info.slope info.transform small big (1 / x ^ 7)]
    at finite
  have fv : V ≠ ∞ := (ENNReal.add_ne_top.mp finite).1
  have point (y) (hy : y ∈ labels (x ^ 2) i) :
      V ≤ ENNReal.ofReal (2 / x ^ 12) * ENNReal.ofReal (c y) := by
    have hc : c y = (V.toReal / 2 + 2 * (Q.floor / Q.M)) * x ^ 12 := by
      apply pay ⟨j, .inl i⟩ rfl info.axis y
      change y ∈ Ioo ((f j).large i).a ((f j).large i).b
      rwa [info.left,info.right]
    rw [← ENNReal.ofReal_mul (by positivity),hc]
    apply le_trans (ENNReal.ofReal_toReal fv).symm.le
    apply ENNReal.ofReal_le_ofReal
    rw [mul_left_comm,div_mul_cancel₀ _ (by positivity : x ^ 12 ≠ 0)]
    linarith only [div_nonneg good.floor good.weight.pos.le]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply le_trans _ (setLIntegral_mono' measurableSet_Ioo point)
  rw [setLIntegral_const,volume_Ioo,cell_width,mul_comm]
  exact le_rfl

theorem RunBudget.low_labels (budget : RunBudget f R p q S σ η)
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ π / 8) (px : 0 < x) (ns : 0 ≤ σ)
    {X : Set ℝ} (T : Finset ↥(f j).grid) (sub : ∀ i ∈ T, labels (x ^ 2) i ⊆ X) :
    let A := 2 * (p * x ^ 6) ^ 2
    (∑ i ∈ T, lowBill f R j i) ≤ ENNReal.ofReal (2 / x ^ 12) *
      (ENNReal.ofReal A * volume X + ENNReal.ofReal (σ / 5 * A * x ^ 30)) := by
  intro A
  obtain ⟨a,ha,all⟩ := budget.2.2.2.2.2.2.2.1
  obtain ⟨c,pay,_,_,ex⟩ := all j
  have apart : (T : Set ↥(f j).grid).PairwiseDisjoint (fun i => labels (x ^ 2) i) :=
    fun _ _ _ _ ne => labels_disjoint (by positivity) (fun h => ne (Subtype.ext h))
  have incl : (⋃ i ∈ T, labels (x ^ 2) i) ⊆ X := iUnion₂_subset sub
  apply (Finset.sum_le_sum fun i _ => low_of_density budget hl hp hs px pay i).trans
  rw [← Finset.mul_sum,← lintegral_biUnion_finset apart (fun _ _ => measurableSet_Ioo)]
  exact mul_le_mul_right (((lintegral_mono_set incl).trans (ex.control X)).trans
    (add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal ha.2) _)
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ha.2 (by positivity)) (by positivity))))) _

/-- Low variation lost to arbitrary boxes. The radii may include the
margins of the split pieces. Each selected cell is charged once. -/
theorem RunBudget.low_boxes (budget : RunBudget f R p q S σ η)
    (hl : 0 ≤ L) (hp : 0 < δ) (cap : δ ≤ slopeCutoffAngle) (px : 0 < x) (ns : 0 ≤ σ)
    {ι : Type} (I : Finset ι) (a t d : ι → ℝ)
    (T : Finset ↥(f j).grid) (hit : ∀ i ∈ T, MeetsBox f j I a t d i) :
    let A := 2 * (p * x ^ 6) ^ 2
    let W := ∑ k ∈ I, ENNReal.ofReal (4 * (d k + (x ^ 2 + 1 / x ^ 3)))
    let E := ∫⁻ u, lineFlux ((axis j).sectionVelocity (capVelocity P.pinwheelCompletion δ)) u
    (∑ i ∈ T, lowBill f R j i) ≤ ENNReal.ofReal (2 / x ^ 12) *
      (ENNReal.ofReal A * (W + E) + ENNReal.ofReal (σ / 5 * A * x ^ 30)) := by
  intro A W E
  have hs : δ ≤ π / 8 := by unfold slopeCutoffAngle at cap; linarith [pi_pos]
  obtain ⟨X,_,cx,cover⟩ := cell_projection hl hp cap px f j I a t d
  exact (budget.low_labels hl hp hs px ns (X := X) T
    (fun i hi => cover i (hit i hi))).trans
      (mul_le_mul_right (add_le_add (mul_le_mul_right cx _) le_rfl) _)

end SquarePacking.WastedSpace.SharpWaste.Gap
