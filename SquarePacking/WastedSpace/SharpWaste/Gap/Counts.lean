module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Equivalent count formulations of a strict three-orientation gap
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans Charging Filter FourAngles

/-- A two-sided power bound with the same scale as the waste. -/
def CountGain (r : ℝ) :=
  ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    let L := (k : ℝ) + r
    let E := L ^ (3 / 5 : ℝ)
    let extra := (orientationPackingNumber 4 L : ℝ) - orientationPackingNumber 3 L
    c * E ≤ extra ∧ extra ≤ 1800 * E

/-- The three orientations may be chosen after seeing the packing. -/
def ManyOutside (r : ℝ) :=
  ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    let L := (k : ℝ) + r
    let E := L ^ (3 / 5 : ℝ)
    ∀ {n : ℕ} (P : Packing (Fin n) L L), P.waste ≤ (coefficientAt r + c) * E →
      ∀ S : Finset Real.Angle, S.card ≤ 3 → c * E ≤ (outsideSet P S).card

variable {r : ℝ}

theorem strict_iff_count_gain (hr : 0 < r) (hu : r < 1) :
    StrictGap r ↔ CountGain r := by
  rw [margin_iff hr]
  constructor
  · rintro ⟨c,pc,gap⟩
    refine ⟨c / 2,half_pos pc,?_⟩
    filter_upwards [gap,upper_limit hr.le hu (lt_add_of_pos_right (coefficientAt r) (half_pos pc)),
      (large_side hr).eventually (eventually_ge_atTop (2000 ^ 5))] with k lo hi large
    intro L E extra
    have pl : 0 < L := by unfold L; positivity
    have pe : 0 < E := Real.rpow_pos_of_pos pl _
    obtain ⟨P,_⟩ := orientationPackingNumber_attained 4 L
    have nn : 0 ≤ orientationWaste 4 L := by
      simpa [orientationWaste,Packing.waste] using P.waste_nonneg pl.le pl.le
    have eq : extra = orientationWaste 3 L - orientationWaste 4 L := by
      unfold extra orientationWaste
      ring
    rw [eq]
    have low : (coefficientAt r + c) * E ≤ orientationWaste 3 L := (le_div_iff₀ pe).mp lo
    have high : orientationWaste 4 L < (coefficientAt r + c / 2) * E := (div_lt_iff₀ pe).mp hi
    have up : orientationWaste 3 L ≤ 1800 * E := three_orientation_upper large
    constructor <;> linarith only [low,high,up,nn]
  rintro ⟨c,pc,gain⟩
  refine ⟨c / 2,half_pos pc,?_⟩
  have test := (((matched_tests hr hu).supply hr hu).families hr).tests hr
  filter_upwards [gain,test.lower hu (sub_lt_self (coefficientAt r) (half_pos pc))]
    with k extra lower
  let L := (k : ℝ) + r
  let E := L ^ (3 / 5 : ℝ)
  have pl : 0 < L := by unfold L; positivity
  have pe : 0 < E := Real.rpow_pos_of_pos pl _
  have lo := ((lt_div_iff₀ pe).mp lower).trans_le (minimumWaste_le_orientationWaste 4 pl.le)
  have h : c * E ≤ (orientationPackingNumber 4 L : ℝ) - orientationPackingNumber 3 L := extra.1
  refine (le_div_iff₀ pe).mpr ?_
  change _ ≤ orientationWaste 3 L
  unfold orientationWaste at lo ⊢
  linarith only [lo,h]

theorem strict_iff_many_outside (hr : 0 < r) :
    StrictGap r ↔ ManyOutside r := by
  rw [margin_iff hr]
  constructor
  · rintro ⟨c,pc,gap⟩
    refine ⟨c / 2,half_pos pc,?_⟩
    filter_upwards [gap] with k hk
    intro L E n P low S hs
    have pl : 0 < L := by unfold L; positivity
    have pe : 0 < E := Real.rpow_pos_of_pos pl _
    have lo := ((le_div_iff₀ pe).mp hk).trans (deletion pl.le P S hs)
    linarith only [lo,low]
  rintro ⟨c,pc,all⟩
  refine ⟨c,pc,?_⟩
  filter_upwards [all] with k bound
  let L := (k : ℝ) + r
  have pl : 0 < L := by unfold L; positivity
  have pe := Real.rpow_pos_of_pos pl (3 / 5)
  obtain ⟨P,S,size,cover⟩ := orientationPackingNumber_attained 3 L
  have eq : orientationWaste 3 L = P.waste := by simp [orientationWaste,Packing.waste]
  apply (le_div_iff₀ pe).mpr
  change _ ≤ orientationWaste 3 L
  rw [eq]
  by_contra! bad
  have impossible := bound P bad.le S size
  have none : outsideSet P S = ∅ := by
    classical
    ext i
    simp [outsideSet,cover i]
  rw [none,Finset.card_empty,Nat.cast_zero] at impossible
  exact (mul_pos pc pe).not_ge impossible

theorem StrictGap.each_orientation (gap : StrictGap r) (hr : 0 < r) :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      let L := (k : ℝ) + r
      let E := L ^ (3 / 5 : ℝ)
      ∀ {n : ℕ} (P : Packing (Fin n) L L), P.waste ≤ (coefficientAt r + c) * E →
        ∀ S : Finset Real.Angle, S.card ≤ 4 → (∀ i, orientation (P.tile i).angle ∈ S) →
          ∀ θ ∈ S, c * E ≤ orientationCount P θ := by
  obtain ⟨c,pc,all⟩ := (margin_iff hr).mp gap
  refine ⟨c / 2,half_pos pc,?_⟩
  filter_upwards [all] with k hk
  intro L E n P low S size cover θ mem
  have pl : 0 < L := by unfold L; positivity
  have pe : 0 < E := Real.rpow_pos_of_pos pl _
  have lo := ((le_div_iff₀ pe).mp hk).trans (delete_one pl.le P S size cover mem)
  linarith only [lo,low]

end SquarePacking.WastedSpace.SharpWaste.Gap
