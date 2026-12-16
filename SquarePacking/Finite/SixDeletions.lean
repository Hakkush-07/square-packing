module

public import SquarePacking.Finite.SixDeletions.Coverage
public import SquarePacking.Finite.SixDeletions.Obstruction

/-! # Six deletions from a square grid

Only the uniform wall and corner construction is needed at sides at
least 14. Five finite inputs lower the square threshold to 9.
The separate corner obstruction at sides 6–9 is not a packing input.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Finite

open SixDeletions

/-- Both dimensions must shrink strictly. No aspect ratio bound is needed. -/
theorem packingNumber_rectangle_six_deletions (h : Uniform) {a b : ℕ} (ha : 14 ≤ a)
    (hb : 14 ≤ b) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxa : x < a) (hyb : y < b) :
    packingNumber x y ≤ a * b - 7 := by
  obtain ⟨μ, hf, _, hm, hc⟩ := covering_measure h ha hb
  have bound := (StrictCover.ofMeasure μ hf hc).capacity hx hy hxa hyb
  rw [StrictCover.total_ofMeasure, hm, mul_one] at bound
  have : packingNumber x y + 6 < a * b := by
    exact_mod_cast (show (packingNumber x y : ℝ) + 6 < (a : ℝ) * b by linarith)
  omega

theorem minimumSide_six_deletions_of_fourteen (h : Uniform) {k : ℕ} (hk : 14 ≤ k) :
    minimumSide (k ^ 2 - 6) = k := by
  obtain ⟨μ, hf, _, hm, hc⟩ := covering_measure h hk hk
  apply (StrictCover.ofMeasure μ hf hc).minimumSide_eq zero_le_one (Nat.sub_le ..)
  have h6 : 6 ≤ k ^ 2 := (show 6 ≤ k by omega).trans (Nat.le_pow (by decide : 0 < 2))
  rw [StrictCover.total_ofMeasure, hm, Nat.cast_sub h6, Nat.cast_pow, mul_one]
  norm_num
  linarith

namespace SixDeletions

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

end SixDeletions

/-- Either side-nine check suffices, without the uniform construction or any other board. -/
theorem minimumSide_75 (h : nine.Certified ∨ nineCross.Certified) : minimumSide 75 = 9 := by
  rcases h with h | h
  · exact Row.minimumSide_eq h (by decide)
  · exact Row.minimumSide_eq h (by decide)

theorem SixDeletions.finite_minimumSide (h : FiniteChecks) {r : Row} (hr : r ∈ rows) :
    minimumSide (r.side ^ 2 - 6) = r.side := by
  rcases List.mem_cons.mp hr with rfl | hr
  · exact minimumSide_75 h.1
  apply Row.minimumSide_eq (h.2 r hr)
  simp only [earlierRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> decide

/-- Arbitrary orientations and boundary contact are allowed. -/
theorem minimumSide_six_deletions (h : Uniform) (small : FiniteChecks)
    {k : ℕ} (hk : 9 ≤ k) : minimumSide (k ^ 2 - 6) = k := by
  rcases lt_or_ge k 14 with hlt | hge
  · interval_cases k
    · exact minimumSide_75 small.1
    · exact finite_minimumSide small (r := ten) (by simp [rows, earlierRows])
    · exact finite_minimumSide small (r := eleven) (by simp [rows, earlierRows])
    · exact finite_minimumSide small (r := twelve) (by simp [rows, earlierRows])
    · exact finite_minimumSide small (r := thirteen) (by simp [rows, earlierRows])
  · exact minimumSide_six_deletions_of_fourteen h hge

theorem six_le_cStar (h : Uniform) (small : FiniteChecks) {k : ℕ} (hk : 9 ≤ k) :
    6 ≤ cStar k :=
  Nat.le_findGreatest (P := fun c => minimumSide (k ^ 2 - c) = k)
    ((show 6 ≤ k by omega).trans (Nat.le_pow (by decide : 0 < 2)))
    (minimumSide_six_deletions h small hk)

theorem seven_le_packingDeficiency (h : Uniform) (small : FiniteChecks)
    {k : ℕ} (hk : 9 ≤ k) : 7 ≤ packingDeficiency k := by
  rw [packingDeficiency_eq_cStar_add_one (by omega)]
  exact Nat.succ_le_succ (six_le_cStar h small hk)

end SquarePacking.Finite
