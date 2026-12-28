module

public import SquarePacking.WastedSpace.SharpWaste.Charging.IntervalCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging a profile without cutting it at the test region

On any unit time interval either the entire smooth estimate is available
or the variation of the original profile is paid from a reserved measure.
The latter is counted just once across the gaps between split slabs.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging

variable {a b l r M : ℝ} {f V : ℝ → ℝ}

private theorem join_short (mono : Monotone V) (ab : a ≤ b)
    (step : ∀ x y, a ≤ x → x ≤ y → y ≤ b → y - x ≤ 1 →
      variation M f x y ≤ ENNReal.ofReal (V y - V x)) :
    variation M f a b ≤ ENNReal.ofReal (V b - V a) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (b - a)
  induction n generalizing b with
  | zero =>
    apply step _ _ le_rfl ab le_rfl
    exact hn.trans (show ((0 : ℕ) : ℝ) ≤ 1 by simp)
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    by_cases short : b - a ≤ 1
    · exact step _ _ le_rfl ab le_rfl short
    have start : a ≤ b - 1 := by linarith
    have stop : b - 1 ≤ b := by linarith
    have left := ih start (fun x y ax xy yb => step _ _ ax xy (yb.trans stop)) (by linarith)
    rw [← variation_add M f start stop]
    apply (add_le_add left (step _ _ start stop le_rfl (by linarith))).trans
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (mono start)) (sub_nonneg.mpr (mono stop))]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-- A single finite reserve for all excluded smooth sections, including
those in disconnected components of the observation region. -/
theorem join_reserve (S : Finset ℝ) (mono : Monotone V) (lr : l ≤ r)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x < y → x + 1 / 8 ≤ y - 1 / 8)
    (room : ∀ x ∈ S, slab x ⊆ Icc l r)
    (ν : Measure ℝ) (fin : ν univ ≠ ∞)
    (step : ∀ x y, l ≤ x → x ≤ y → y ≤ r → y - x ≤ 1 → (∀ z ∈ Icc x y, outside S z) →
      variation M f x y ≤ ENNReal.ofReal (V y - V x) ∨ variation M f x y ≤ ν (Ioc x y)) :
    variation M f l r ≤ (∑ x ∈ S, variation M f (x - 1 / 8) (x + 1 / 8)) +
      ENNReal.ofReal (V r - V l) + ν univ := by
  let W := fun t => V t + ν.real (Iic t)
  have finite (U : Set ℝ) := ne_top_of_le_ne_top fin (measure_mono (subset_univ U))
  have inc (x y : ℝ) (xy : x ≤ y) : ν.real (Iic x) ≤ ν.real (Iic y) :=
    measureReal_mono (Iic_subset_Iic.mpr xy) (finite _)
  have mw : Monotone W := fun x y xy => add_le_add (mono xy) (inc x y xy)
  apply le_trans (variation_join _ mw lr sep room ?_)
  · rw [add_assoc]
    apply add_le_add le_rfl
    calc
      _ ≤ ENNReal.ofReal ((V r - V l) + ν.real univ) := by
        apply ENNReal.ofReal_le_ofReal
        unfold W
        linarith only [measureReal_mono (μ := ν) (subset_univ (Iic r)) fin,
          measureReal_nonneg (μ := ν) (s := Iic l)]
      _ = _ := by rw [ENNReal.ofReal_add (sub_nonneg.mpr (mono lr)) measureReal_nonneg,
        measureReal_def,ENNReal.ofReal_toReal fin]
  intro a b la ab br clear
  apply join_short mw ab
  intro x y ax xy yb short
  rcases step _ _ (la.trans ax) xy (yb.trans br) short
    (fun z hz => clear _ (Icc_subset_Icc ax yb hz)) with cost|cost
  · apply cost.trans
    apply ENNReal.ofReal_le_ofReal
    unfold W
    linarith only [inc x y xy]
  apply cost.trans
  have diff : Iic y \ Iic x = Ioc x y := by ext t; simp [and_comm]
  have val := measureReal_sdiff (μ := ν) (Iic_subset_Iic.mpr xy) measurableSet_Iic (finite _)
  rw [diff] at val
  calc
    _ = ENNReal.ofReal (ν.real (Ioc x y)) := (ENNReal.ofReal_toReal (finite _)).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      unfold W
      linarith only [val,mono xy]

end SquarePacking.WastedSpace.SharpWaste.Gap
