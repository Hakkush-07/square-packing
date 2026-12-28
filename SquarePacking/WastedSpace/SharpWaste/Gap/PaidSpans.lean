module

public import SquarePacking.WastedSpace.SharpWaste.Gap.CutSum
public import SquarePacking.WastedSpace.SharpWaste.Gap.SpanTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two-span lower bound for a full transverse variation
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

variable {v g : Point → ℝ} {s C : ℝ} (G : TransverseFlow v s)

private theorem sum_prices {t l r a b c d w : ℝ≥0∞}
    (first : l ≤ t * (a + w * b)) (second : l ≤ t * (c + w * d))
    (f : 2 * (a + c) ≤ r) (e : 2 * (b + d) ≤ r) :
    4 * l ≤ t * ((1 + w) * r) := by
  calc
    _ = 2 * (l + l) := by ring
    _ ≤ 2 * (t * (a + w*b) + t * (c + w*d)) := mul_le_mul_right (add_le_add first second) _
    _ = t * (2*(a + c) + w * (2*(b + d))) := by ring
    _ ≤ t * (r + w * r) := mul_le_mul_right (add_le_add f (mul_le_mul_right e _)) _
    _ = _ := by ring

/-- The factor four comes from two spans and from converting
one-sided gains to absolute changes. Both choices of the global sign
give the very same physical difference. -/
theorem paid_spans (hv : ContDiff ℝ 1 v)
    (speed : ∀ x t, ENNReal.ofReal |v (x, t)| ≤ lineFlux v t)
    (mg : Measurable g) (nn : ∀ z, 0 ≤ g z) (cap : ∀ z, g z ≤ C)
    (fin : (∫⁻ z, ENNReal.ofReal (g z)) ≠ ∞) {y h : ℝ} {positive : Bool}
    {d : TransportDirection} {U A B : ℝ≥0∞}
    (spans : ∀ right, let k := clockShift d right positive h
      U ≤ A * (totalPrice G g y right (-k) + B * totalPrice G g y right k)) :
    4 * U ≤ A * ((1+B) * (variationAt G g h + 12 * flightTax (v := v) C h)) := by
  have right := spans true
  have left := spans false
  dsimp only at right left
  rw [clock_opposite,neg_neg] at left
  have p := opposite_prices G hv speed mg nn cap fin y h
  have n := opposite_prices G hv speed mg nn cap fin y (-h)
  have tax : flightTax (v := v) C (-h) = flightTax (v := v) C h := by
    unfold flightTax
    rw [abs_neg]
  rw [neg_neg,tax,variation_neg G hv mg] at n
  rcases clock_sign d true positive h with eq|eq
  · rw [eq] at right left
    exact sum_prices right left p n
  rw [eq,neg_neg] at right left
  exact sum_prices right left n p

/-- Although the half-planes are infinite, each field is supported
on finitely many compact transported strips. -/
theorem reading_finite {ι α : Type} {tile : ι → UnitSquare} {δ p b : ℝ}
    (S : Finset α) (T : α → Tube tile δ) (U : α → Work) (nb : 0 ≤ b) (sep : 2 * b < p) :
    (∫⁻ z, ENNReal.ofReal (reading (field S T U) p b z)) ≠ ∞ := by
  let A := fun i => (fun z : Point => ((T i).F.position z.1 z.2,z.1)) ''
    (Icc (U i).first (U i).last ×ˢ Icc (T i).a (T i).b)
  let X := ⋃ i ∈ S, A i
  have c : IsCompact X :=
    S.finite_toSet.isCompact_biUnion (fun i _ =>
      (isCompact_Icc.prod isCompact_Icc).image ((T i).F.continuous_position.prodMk continuous_fst))
  let w := X.indicator fun _ => ENNReal.ofReal (p - 2*b)
  have fin : (∫⁻ z, w z) ≠ ∞ := by
    unfold w
    rw [lintegral_indicator c.measurableSet,setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top c.measure_lt_top.ne
  apply ne_top_of_le_ne_top fin
  apply lintegral_mono
  intro z
  by_cases nz : field S T U z.2 z.1 = 0
  · simp [reading,nz,truncate_low sep nb]
  obtain ⟨i,hi,ht,hx⟩ := active_strip (z := z) nz
  have mem : z ∈ X := by
    refine mem_iUnion₂.mpr ⟨i,hi,(z.2,(T i).F.label z),⟨ht,?_,?_⟩,?_⟩
    · exact ((T i).F.strictMono_position z.2).le_iff_le.mp
        (hx.1.le.trans_eq ((T i).F.position_label z).symm)
    · exact ((T i).F.strictMono_position z.2).le_iff_le.mp
        (((T i).F.position_label z).trans_le hx.2.le)
    exact Prod.ext ((T i).F.position_label z) rfl
  unfold w
  rw [indicator_of_mem mem]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (sub_nonneg.mpr sep.le)
    (min_le_left ..))

end SquarePacking.WastedSpace.SharpWaste.Gap
