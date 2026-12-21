module

public import SquarePacking.Finite.StrictCover

/-! # The five finite certificate budgets -/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite.SixDeletions

/-- The certificates for 75 and 94 squares use selectors as well as a measure. -/
structure Row where
  side : ℕ
  threshold : ℕ
  measureCost : ℕ
  selectorCost : ℕ

def nine : Row := ⟨9, 997950000, 65522775876, 9281277632⟩
def nineCross : Row := { nine with threshold := 997500000 }
def ten : Row := ⟨10, 999960000, 92481790752, 1507465824⟩
def eleven : Row := ⟨11, 1000000000, 114999519768, 0⟩
def twelve : Row := ⟨12, 999475000, 137926833388, 0⟩
def thirteen : Row := ⟨13, 999970000, 162965845396, 0⟩

def earlierRows : List Row := [ten, eleven, twelve, thirteen]
def rows : List Row := nine :: earlierRows

def Row.Certified (r : Row) : Prop :=
  ∃ D : StrictCover r.side r.side r.threshold,
    D.μ.real Set.univ = r.measureCost ∧ ∑ j, (D.selector j).weight = (r.selectorCost : ℝ)

/-- Each side-nine replay supplies a sufficient threshold for the same charges. -/
def FiniteChecks : Prop :=
  (nine.Certified ∨ nineCross.Certified) ∧ ∀ r ∈ earlierRows, r.Certified

theorem Row.minimumSide_eq {r : Row} (hr : r.Certified)
    (hcost : r.measureCost + r.selectorCost < (r.side ^ 2 - 6) * r.threshold) :
    minimumSide (r.side ^ 2 - 6) = r.side := by
  obtain ⟨D, hm, hs⟩ := hr
  apply D.minimumSide_eq (Nat.cast_nonneg _) (Nat.sub_le ..)
  rw [StrictCover.total, hm, hs]
  exact_mod_cast hcost

end SquarePacking.Finite.SixDeletions
