module

public import SquarePacking.Finite.SixDeletions.Coverage
public import SquarePacking.Finite.SixDeletions.Obstruction

/-! # Six deletions from a square grid

Only the uniform wall and corner construction is needed at sides at
least 14. Four earlier finite inputs lower the square threshold to 10.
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

/-- The non-measure cost is needed only by the 94-square certificate. -/
structure Row where
  side : ℕ
  threshold : ℕ
  measureCost : ℕ
  selectorCost : ℕ

def ten : Row := ⟨10, 999960000, 92481790752, 1507465824⟩
def eleven : Row := ⟨11, 1000000000, 114999519768, 0⟩
def twelve : Row := ⟨12, 999475000, 137926833388, 0⟩
def thirteen : Row := ⟨13, 999970000, 162965845396, 0⟩

def rows : List Row := [ten, eleven, twelve, thirteen]

def Row.Certified (r : Row) : Prop :=
  ∃ D : StrictCover r.side r.side r.threshold,
    D.μ.real Set.univ = r.measureCost ∧ ∑ j, (D.selector j).weight = (r.selectorCost : ℝ)

def FiniteChecks : Prop := ∀ r ∈ rows, Row.Certified r

theorem finite_minimumSide (h : FiniteChecks) {r : Row} (hr : r ∈ rows) :
    minimumSide (r.side ^ 2 - 6) = r.side := by
  have hcost : r.measureCost + r.selectorCost < (r.side ^ 2 - 6) * r.threshold := by
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨D, hm, hs⟩ := h r hr
  apply D.minimumSide_eq (Nat.cast_nonneg _) (Nat.sub_le ..)
  rw [StrictCover.total, hm, hs]
  exact_mod_cast hcost

end SixDeletions

/-- Arbitrary orientations and boundary contact are allowed. -/
theorem minimumSide_six_deletions (h : Uniform) (small : FiniteChecks)
    {k : ℕ} (hk : 10 ≤ k) : minimumSide (k ^ 2 - 6) = k := by
  rcases lt_or_ge k 14 with hlt | hge
  · interval_cases k
    · exact finite_minimumSide small (r := ten) (by simp [rows])
    · exact finite_minimumSide small (r := eleven) (by simp [rows])
    · exact finite_minimumSide small (r := twelve) (by simp [rows])
    · exact finite_minimumSide small (r := thirteen) (by simp [rows])
  · exact minimumSide_six_deletions_of_fourteen h hge

theorem six_le_cStar (h : Uniform) (small : FiniteChecks) {k : ℕ} (hk : 10 ≤ k) :
    6 ≤ cStar k :=
  Nat.le_findGreatest (P := fun c => minimumSide (k ^ 2 - c) = k)
    ((show 6 ≤ k by omega).trans (Nat.le_pow (by decide : 0 < 2)))
    (minimumSide_six_deletions h small hk)

theorem seven_le_packingDeficiency (h : Uniform) (small : FiniteChecks)
    {k : ℕ} (hk : 10 ≤ k) : 7 ≤ packingDeficiency k := by
  rw [packingDeficiency_eq_cStar_add_one (by omega)]
  exact Nat.succ_le_succ (six_le_cStar h small hk)

end SquarePacking.Finite
