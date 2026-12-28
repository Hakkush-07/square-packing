module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Paired
public import SquarePacking.WastedSpace.SharpWaste.Gap.FamilyPrice
public import SquarePacking.WastedSpace.SharpWaste.Typical.Profiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Agreement on the very windows that certify near equality
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans ThreeAngles Typical FourAngles Real

/-- The same family gives the six near-equality charges, principal
intervals on typical sections and simultaneous agreement on good
paths through any section. The threshold for agreement is b L^(-1/5).
Both exceptional sets can be made small after fixing b. -/
theorem shared_profiles {r u v τ q η b : ℝ} (hr : 0 < r) (hu : r < 1)
    (pu : 0 < u) (pv : 0 < v) (pt : 0 < τ) (pq : 0 < q) (pη : 0 < η)
    (tiny : 9 * u < optimizer r)
    (gap : u * (2 * optimizer r / 3) * √(2 * optimizer r) < 8 * v)
    (pb : 0 < b) (sb : 4 * b ≤ √(2 * optimizer r) / 2) :
    ∃ ε > (0 : ℝ), ε ≤ 1 ∧ ε ≤ η ∧ ∀ᶠ k : ℕ in atTop,
      let L := (k : ℝ) + r
      let x := rootScale L
      ∀ {n : ℕ} (P : Packing (Fin n) L L), P.UsesAtMost 3 →
        P.waste ≤ (coefficientAt r + ε) * L ^ (3 / 5 : ℝ) →
        ∃ δ, 0 < δ ∧ δ ≤ Real.pi / 8 ∧
          Separated P.pinwheelCompletion δ x (optimizer r) u η ∧
          ∃ z : Fin n, let d := (P.tile z).inclination * L ^ (1 / 5 : ℝ)
          d ∈ Icc (√(2 * optimizer r) / 2) (2 * √(2 * optimizer r)) ∧
          HighAt P (2 * optimizer r) d ∧
          ∃ ζ ∈ Ioc 0 η, Bundle (priced b) P δ ε r ζ d (fun j _ _ _ bill =>
            Lines P.pinwheelCompletion δ j x (optimizer r) r u v τ q bill) := by
  have pf : 0 < coefficientAt r := mul_pos (by norm_num) (optimizer_pos hu)
  have hm : 1 ≤ coefficientAt r + 1 := le_add_of_nonneg_left pf.le
  exact principal_profiles_with hr hu pu pv pt pq pη tiny gap
    (priced_families hr hm ((paired_tests hr hu hm pb sb).supply_for hr (zero_lt_one.trans_le hm)))

end SquarePacking.WastedSpace.SharpWaste.Gap
