module

public import SquarePacking.WastedSpace.SharpWaste.Spans.StageChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exceptional area after the two selections

Use the same exceptional sets for all allowed choices of working ends.
At fixed parameters their combined area is of order at most x^34, two
powers below the comparison scale x^36.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z B : ℝ} {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}

def missingPrice (C B N : ℝ) :=
  B * C / 3 + 75 * ((diskArea 200).toReal * C) / N

theorem missing_bound {C w : ℝ} (px : 1 ≤ x) (pb : 0 < B) (pn : 0 < N)
    (pc : 0 < C) (low : w ≤ C * x ^ 18) :
    B * w / (3 * x ^ 2 * (1 / x ^ 6) ^ 3) +
      75 * ((diskArea 200).toReal * w) / (N * (1 / x ^ 6)) ≤
        missingPrice C B N * x ^ 34 := by
  have p := zero_lt_one.trans_le px
  have first : B * w / (3 * x ^ 2 * (1 / x ^ 6) ^ 3) ≤ B * C / 3 * x ^ 34 := by
    calc
      _ ≤ B * (C * x ^ 18) / (3 * x ^ 2 * (1 / x ^ 6) ^ 3) := by gcongr
      _ = _ := by field_simp
  have second : 75 * ((diskArea 200).toReal * w) / (N * (1 / x ^ 6)) ≤
      75 * ((diskArea 200).toReal * C) / N * x ^ 34 := by
    calc
      _ ≤ 75 * ((diskArea 200).toReal * (C * x ^ 18)) / (N * (1 / x ^ 6)) := by gcongr
      _ = 75 * ((diskArea 200).toReal * C) / N * x ^ 24 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ px (by decide : 24 ≤ 34)) (by positivity)
  rw [missingPrice,add_mul]
  exact add_le_add first second

def Guaranteed (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z) (H : ℝ) :=
  ∀ j, ∃ X : Set Point, MeasurableSet X ∧ volume X ≤ ENNReal.ofReal (H * x ^ 34) ∧
    ∀ R : Index f → Work, (∀ i, Adjusted (windows f i) (R i)) →
    ∀ z, eligible P (axis j) M (1 / x ^ 6) α δ k X z →
      TraceFit P (axis j) δ (3 * x ^ 2) α (1 / x ^ 6) z ∧
      ∃ i : ↥(f j).chosen, z.1 ∈ closedStrip ((f j).short i) z.2 ∧
        z.2 ∈ Ioo (R ⟨j,.inr i⟩).first (R ⟨j,.inr i⟩).last

theorem Anchors.guaranteed {C : ℝ} (chosen : Anchors f B) (hl : 0 ≤ L) (px : 1 ≤ x)
    (pb : 0 < B) (pn : 0 < N) (pc : 0 < C) (low : P.waste ≤ C * x ^ 18)
    (start : s ≤ -4) (stop : L + 5 ≤ r) :
    Guaranteed f (missingPrice C B N) := by
  intro j
  have p := zero_lt_one.trans_le px
  obtain ⟨X,mx,bx,launch,fit⟩ := chosen j
  obtain ⟨Y,my,by',cover⟩ := launch.cover start stop pn (by positivity)
  refine ⟨X ∪ Y,mx.union my,?_,?_⟩
  · have nw := P.waste_nonneg hl hl
    refine (measure_union_le X Y).trans ((add_le_add bx by').trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (missing_bound px pb pn pc low)
  rintro R near z ⟨board,out,flat,cap⟩
  refine ⟨fit z ⟨board,fun h => out (.inl h),flat,cap⟩,?_⟩
  exact cover (fun i => R ⟨j,.inr i⟩) (fun i => near ⟨j,.inr i⟩) z board
    ⟨board,fun h => out (.inl h),flat,cap⟩ (fun h => out (.inr h))

end SquarePacking.WastedSpace.SharpWaste.Spans
