module

public import SquarePacking.WastedSpace.Slicing.Pairs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # From six variation budgets to the explicit angular estimate -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.Slicing

open MeasureTheory Set Real
open scoped ENNReal

variable {n : ℕ} {L : ℝ} {P : Packing (Fin n) L L}

private theorem label (q : UnitSquare) : 0.85 * q.inclination ≤ sin q.inclination := by
  have h := q.inclination_nonneg
  have b : q.inclination ≤ 0.8 := by linarith [q.inclination_le,pi_lt_d2]
  linarith only [sin_ge_sub_cube h,h,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h b 2) h]

private theorem perpendicular {T : Dir → Edge P → Trace}
    (s : Sweep (zones P) (signs P) T weight) (i : Fin 3) :
    3.4 * √P.angularEnergy ≤
      (∫ y, allotment (zones P) T weight (i,true) y) +
      (∫ y, allotment (zones P) T weight (i,false) y) := by
  let A := allotment (zones P) T weight
  have non (a y) : 0 ≤ A a y := by
    have b : 0 ≤ tests (T a) weight y :=
      Finset.sum_nonneg fun e _ => indicator_nonneg (fun _ _ => s.nonneg e) _
    exact b.trans (s.estimate a y).1
  let f := A (i,true)
  let g := A (i,false)
  let w (k : Fin n) := (1.7 * (P.tile k).inclination) ^ 2
  have hf : Integrable f := (s.total _).1
  have hg : Integrable g := (s.total _).1
  have comp (p : Point) :
      P.weightDensity w ((axes i).coord p) ≤ f p.1 * g p.2 := by
    by_cases inside : ∃ k, (axes i).coord p ∈ (P.tile k).openTile
    · obtain ⟨k,hk⟩ := inside
      rw [P.weightDensity_of_mem _ hk]
      have u : 2 * sin (P.tile k).inclination ≤ f p.1 :=
        (s.estimate (i,true) p.1).2 (.inl k) p.2 hk
      have v : 2 * sin (P.tile k).inclination ≤ g p.2 :=
        (s.estimate (i,false) p.2).2 (.inl k) p.1 hk
      unfold w
      rw [sq]
      exact mul_le_mul (by linarith [label (P.tile k)]) (by linarith [label (P.tile k)])
        (mul_nonneg (by norm_num) (P.tile k).inclination_nonneg) (non _ _)
    push Not at inside
    rw [P.weightDensity_of_outside _ inside]
    exact mul_nonneg (non _ _) (non _ _)
  have hi := P.integrable_weightDensity w
  have mp := (axes i).measurePreserving_coord
  have bound := integral_mono ((mp.integrable_comp hi.aestronglyMeasurable).mpr hi)
    (hf.mul_prod hg) comp
  simp only [Function.comp_apply] at bound
  rw [mp.integral_comp ((axes i).continuous_coord.measurable.measurableEmbedding
    (axes i).coord_injective) _,P.integral_weightDensity,
    Measure.volume_eq_prod,integral_prod_mul f g] at bound
  have eq : ∑ k, w k = 1.7 ^ 2 * P.angularEnergy := by
    simp only [w,mul_pow,Packing.angularEnergy,Finset.mul_sum]
  rw [eq] at bound
  have energy : 0 ≤ P.angularEnergy := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change _ ≤ (∫ x, f x) + ∫ x, g x
  apply (sq_le_sq₀ (by positivity)
    (add_nonneg (integral_nonneg (fun _ => non _ _)) (integral_nonneg (fun _ => non _ _)))).mp
  rw [mul_pow,sq_sqrt energy]
  linarith only [bound,sq_nonneg ((∫ x, f x) - ∫ x, g x)]

/-- The six equally spaced directions already suffice with slack. -/
theorem angular (checks : Checks) (hl : 0 ≤ L) (P : Packing (Fin n) L L) :
    √P.angularEnergy ≤ 17 * P.waste := by
  obtain ⟨T,h⟩ := assemble checks hl P
  have sum := h.bound
  rw [waste P hl,Fintype.sum_prod_type] at sum
  simp only [Fintype.sum_bool,Fin.sum_univ_three] at sum
  linarith only [sum,perpendicular h 0,perpendicular h 1,perpendicular h 2,P.waste_nonneg hl hl]

end SquarePacking.WastedSpace.Slicing
