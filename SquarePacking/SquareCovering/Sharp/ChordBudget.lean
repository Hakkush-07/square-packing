module

public import SquarePacking.SquareCovering.Sharp.PrivateChords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The private trims cost less than the row error -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ η ρ κ τ K a b l r s u z A B D M R : ℝ}
    {d : TransportDirection} {H w : ℝ → ℝ} {α : Type*} {S : Finset α} {I : α → BoardIndex n}
    {x : α → ℝ}
variable {v y o : ℝ}

structure PricedRow (t : Fin n → UnitSquare) (L : ℝ) (d : TransportDirection)
    (I : α → BoardIndex n) (S : Finset α) (x : α → ℝ) (a D z B : ℝ)
    (l r u ρ A : ℝ) (H : ℝ → ℝ) : Prop extends ChordRow (complete t L) d I S x a D z B where
  price : BoardPrice t L d l r u ρ A H
  position : ∀ i ∈ S, transverse (complete t L) d 1 (I i) ∈ Icc l r
  height : ∀ i ∈ S, |level (complete t L) d (I i) - u| ≤ 1
  budget : rowError A ρ ≤ B

def innerChord (t : Fin n → UnitSquare) (L : ℝ) (d : TransportDirection) (H : ℝ → ℝ)
    (ρ : ℝ) (i : BoardIndex n) (o : ℝ) :=
  let c := transverse (complete t L) d 1 i - o
  let h := trimAt t L d H ρ i
  Ioo (c - 1 / 2 + h) (c + 1 / 2 - h)

namespace PricedRow

variable (P : PricedRow t L d I S x a D z B l r u ρ A H)
include P

theorem trim (i) (hi : i ∈ S) :
    (complete t L (I i)).inclination ≤ trimAt t L d H ρ (I i) ∧
      trimAt t L d H ρ (I i) ≤ 1 / 64 :=
  P.price.trim (P.position i hi) (P.height i hi)

theorem inner (i) (hi : i ∈ S) :
    innerChord t L d H ρ (I i) o ⊆ coreChord (complete t L) d (I i) o := by
  have h := (P.trim i hi).1
  exact Ioo_subset_Ioo (by linarith) (by linarith)

theorem unique (i) (hi : i ∈ S) (v) (hv : v ∈ innerChord t L d H ρ (I i) o)
    (hy : |y - z| ≤ 2 / 5) :
    ∀ j, d.physical (o + v, y) ∈ (complete t L j).closedTile → j = I i := by
  apply P.price.unique (P.position i hi) (P.height i hi)
  · exact abs_lt.mpr (by constructor <;> linarith [hv.1,hv.2])
  rw [abs_sub_comm] at hy
  exact (abs_sub_le _ z _).trans (by
    rw [abs_sub_comm y, abs_sub_comm z (level _ _ _)]
    linarith [P.close i hi])

theorem apart (o : ℝ) (tiny : B ≤ 1 / 64) :
    (S : Set α).PairwiseDisjoint (fun i => innerChord t L d H ρ (I i) o) := by
  intro i hi j hj ne
  apply disjoint_left.mpr
  intro v vi vj
  have hy : |z - z| ≤ 2 / 5 := by simp; norm_num
  have m := P.toChordRow.inside tiny hy i hi v (P.inner i hi vi)
  exact ne (P.once hi hj (P.unique j hj v vj hy _
    ((complete t L _).openTile_subset_closedTile m)))

theorem total_trim (tiny : B ≤ 1 / 64) :
    (∑ i ∈ S, trimAt t L d H ρ (I i)) ≤ B := by
  let X := transverse (complete t L) d 1
  let J := fun i => Icc (X (I i)) (X (I i) + ρ / 2)
  have D' := P.price.cost
  have pr := D'.pos
  have sr := D'.narrow
  have sub (i) (hi : i ∈ S) : J i ⊆ Icc l (r + 1) :=
    Icc_subset_Icc (P.position i hi).1 (by unfold X; linarith [(P.position i hi).2])
  have apart : (S : Set α).PairwiseDisjoint J := by
    have inside (i) (hi : i ∈ S) : J i ⊆ innerChord t L d H ρ (I i) 0 := by
      have b := (P.trim i hi).2
      unfold J X innerChord
      dsimp only
      exact Icc_subset_Ioo (by linarith) (by linarith)
    exact fun i hi j hj ne => (P.apart 0 tiny hi hj ne).mono (inside i hi) (inside j hj)
  have bill : (∑ i ∈ S, ∫ x in J i, H x) ≤ A := by
    rw [← integral_biUnion_finset S (s := J) (fun _ _ => measurableSet_Icc) apart
      (fun _ _ => D'.cont.integrableOn_Icc)]
    exact (setIntegral_mono_set D'.cont.integrableOn_Icc (ae_of_all _ D'.nn)
      (Eventually.of_forall (iUnion₂_subset sub))).trans D'.mass
  have nn : 0 ≤ A := (integral_nonneg D'.nn).trans D'.mass
  simp only [trimAt,fee,← Finset.mul_sum,← Finset.sum_div]
  apply le_trans _ P.budget
  unfold rowError
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right bill (sq_nonneg ρ),mul_nonneg nn pr.le,
    mul_le_mul_of_nonneg_left sr (mul_nonneg nn pr.le)]

theorem cores (tiny : B ≤ 1 / 64) (ho : |o - a| ≤ 1) :
    ∃ l' r', Icc 10 (D - 10) ⊆ Icc l' r' ∧
      Cores S (fun i => innerChord t L d H ρ (I i) o)
        (fun i => 2 * trimAt t L d H ρ (I i)) l' r' (2 * B) := by
  obtain ⟨l',r',lr,lo,hi,len,pos⟩ := P.span
  refine ⟨l'-o, r'-o, Icc_subset_Icc (by linarith [abs_le.mp ho]) (by linarith [abs_le.mp ho]),
    by linarith, by linarith, P.apart o tiny, fun _ _ => measurableSet_Ioo, ?_, ?_⟩
  · intro i m v hv
    have p := pos i m
    have h := (complete t L (I i)).inclination_nonneg.trans (P.trim i m).1
    constructor <;> linarith [hv.1,hv.2,p.1,p.2]
  intro i m
  obtain ⟨n,b⟩ := P.trim i m
  refine ⟨by linarith [(complete t L (I i)).inclination_nonneg], by linarith, ?_⟩
  rw [innerChord, Real.volume_real_Ioo, max_eq_left (by linarith)]
  ring

end PricedRow

end SquarePacking.SquareCovering.Sharp
