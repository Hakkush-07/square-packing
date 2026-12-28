module

public import SquarePacking.WastedSpace.SharpWaste.Spans.FieldValues
public import SquarePacking.WastedSpace.SharpWaste.Spans.EnergyBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transfer of the short profile to physical points

The upper bound applies everywhere. The lower comparison uses
flatness in the eligible angle range and pays for the missing set.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ} {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {C F B : ℝ}

def rowSignal (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) :=
  comparisonField (windows f) R (long f) (axis j)

def rowError (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) (C : ℝ) :=
  stripSum (f j).short (fun i => R ⟨j, .inr i⟩) C

def RowPieces (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) :=
  Pieces (shortSet (windows f) (long f) (axis j)) (windows f) R (axis j) (2 * k * (1 / x ^ 6))

theorem row_above (data : RowPieces f R j)
    (cmp : ComparisonBounds (f j) (fun i => R ⟨j, .inr i⟩) C F) (z : Point) :
    above (rowSignal f R j) (magnitude P.pinwheelCompletion δ (axis j)) z.2 z.1 ≤
      rowError f R j C z := by
  by_cases h : rowSignal f R j z.2 z.1 = 0
  · rw [above,h,ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (show
      0 ≤ magnitude P.pinwheelCompletion δ (axis j) (z.1,z.2) from norm_nonneg _))]
    exact zero_le
  obtain ⟨i,hi,ht,hx⟩ := active_strip (z := z) h
  obtain ⟨i,rfl⟩ := of_short_index f hi
  have eq := Pieces.value_eq data hi (z := z) ht hx
  rw [above,rowSignal,comparisonField,eq]
  apply le_trans _ (strip_le (f j).short (fun i => R ⟨j,.inr i⟩) i (C := C) (z := z) ht hx)
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mpr
    (cmp.2 i z ht ⟨hx.1.le,hx.2.le⟩).1)

def highPrice (x C B k w : ℝ) :=
  ENNReal.ofReal ((6 * x ^ 2 + 3) * C * ((diskArea 200).toReal * w)) +
    ENNReal.ofReal (k * (1 / x ^ 6)) * ENNReal.ofReal (B * x ^ 34)

def HighBound (P : Packing (Fin n) L L) (d : TransportDirection)
    (δ M e α k slack : ℝ) (V : ℝ → ℝ → ℝ) (E : Point → ℝ≥0∞) :=
  ∀ z, eligible P d M e α δ k ∅ z →
    ENNReal.ofReal (magnitude P.pinwheelCompletion δ d z - V z.2 z.1) ≤
      E z + ENNReal.ofReal slack

theorem row_transfer (data : RowPieces f R j) (hl : 0 ≤ L) (pd : 0 < δ) (nc : 0 ≤ C)
    (adj : ∀ i, Adjusted (windows f i) (R i))
    (work : ∃ η κ, ∀ i, ∃ B H, (windows f i).Ready (R i) ρ η κ B H)
    (covers : Guaranteed f B)
    (cmp : ComparisonBounds (f j) (fun i => R ⟨j, .inr i⟩) C F) :
    ∃ E : Point → ℝ≥0∞, Measurable E ∧ (∫⁻ z, E z) ≤ highPrice x C B k P.waste ∧
      (∀ z : Point, above (rowSignal f R j) (magnitude P.pinwheelCompletion δ (axis j))
        z.2 z.1 ≤ E z) ∧
      HighBound P (axis j) δ M (1 / x ^ 6) α k (comparisonSlack F N α (x ^ 2) ξ (1 / x ^ 6))
        (rowSignal f R j) E := by
  obtain ⟨X,mx,sx,hit⟩ := covers j
  obtain ⟨Y,my,sy,inside⟩ := open_strips (f j).short
  obtain ⟨η,κ,ready⟩ := work
  have me := strip_sum (f j).short (fun i => R ⟨j,.inr i⟩) (ρ := ρ) (η := η) (κ := κ)
    (fun i => ready ⟨j,.inr i⟩) (P.pinwheelCompletion_disjoint hl hl) pd nc
  let E := rowError f R j C
  let extra := (X ∪ Y).indicator (fun _ => ENNReal.ofReal (k * (1 / x ^ 6)))
  have above' (z) := row_above data cmp z
  refine ⟨fun z => E z + extra z,me.1.add (measurable_const.indicator (mx.union my)),?_,
    fun z => (above' z).trans (le_add_right le_rfl),?_⟩
  · unfold E rowError extra
    rw [lintegral_add_left me.1,me.2,lintegral_indicator (mx.union my),setLIntegral_const]
    have small := measure_union_le (μ := volume) X Y
    rw [sy,add_zero] at small
    exact add_le_add (ENNReal.ofReal_le_ofReal cmp.1) (mul_le_mul_right (small.trans sx) _)
  rintro z ⟨board,_,flat,band⟩
  by_cases bad : z ∈ X ∪ Y
  · have a := Pieces.field_cap data (show 0 ≤ 2 * k * (1 / x ^ 6) by
      linarith only [(norm_nonneg _).trans band.2]) z.2 z.1
    have le := (sub_le_self (magnitude P.pinwheelCompletion δ (axis j) z) a.1).trans band.2
    dsimp only [extra]
    rw [indicator_of_mem bad]
    exact (ENNReal.ofReal_le_ofReal le).trans (le_add_right (le_add_left le_rfl))
  obtain ⟨fit,i,hx,ht⟩ := hit R adj z ⟨board,fun h => bad (.inl h),flat,band⟩
  have loc := inside z (fun h => bad (.inr h)) i hx
  have time := Ioo_subset_Icc_self ht
  have val := Pieces.value_eq data (short_index f j i) (z := z) time loc
  have hi := (cmp.2 i z time hx).2 fit band.2
  have eq : rowSignal f R j z.2 z.1 = ((f j).short i).value (R ⟨j,.inr i⟩) z.2 := val
  rw [eq]
  refine (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mpr
    (hi.trans_eq (add_assoc ..)))).trans ((ENNReal.ofReal_add_le ..).trans ?_)
  exact add_le_add (le_add_right (strip_le (f j).short (fun i => R ⟨j,.inr i⟩)
    i (z := z) time loc)) le_rfl

end SquarePacking.WastedSpace.SharpWaste.Spans
