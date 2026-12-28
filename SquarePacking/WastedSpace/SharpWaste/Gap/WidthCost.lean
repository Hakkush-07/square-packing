module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Correction
public import SquarePacking.WastedSpace.SharpWaste.Spans.PairPhase
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A planar charge for the error of two high widths
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real

variable {n : ℕ} {L δ x γ t s r y p H B : ℝ} {P : Packing (Fin n) L L}
    {d : TransportDirection}

def high (P : Packing (Fin n) L L) (d : TransportDirection) (γ : ℝ) (z : Point) :=
  highBit γ (raw P.tile (d.physical z))

theorem high_measurable (P : Packing (Fin n) L L) (d : TransportDirection) (γ : ℝ) :
    Measurable (high P d γ) :=
  Measurable.ite (measurableSet_eq_fun
    ((measurable_tileField _ P.disjoint _).comp d.physical.continuous.measurable)
    measurable_const) measurable_const measurable_const

def remainderAt (P : Packing (Fin n) L L) (δ γ : ℝ) (d : TransportDirection) (z : Point) :=
  windowSource P.pinwheelCompletion δ d z - (1 - cos γ) * high P d γ z

def WidthCost (P : Packing (Fin n) L L) (δ γ : ℝ) (d : TransportDirection)
    (p : ℝ) (w : Point → ℝ≥0∞) :=
  ∀ a b u : ℝ, |a - b| ≤ 3 * p →
    ENNReal.ofReal |remainderAt P δ γ d (a,u) - remainderAt P δ γ d (b,u)| ≤ w (a,u) + w (b,u)

/-- Both costs are ordinary planar densities. Only the transverse
variation term pays a factor of p for the distance between paths. -/
theorem width_cost :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ {n : ℕ} {L δ t γ p : ℝ} (P : Packing (Fin n) L L),
    0 ≤ L → 0 < δ → δ ≤ π / 8 → 0 < γ → 0 ≤ t → 2 * t ≤ γ → 0 ≤ p →
    SingleHigh P.pinwheelCompletion δ t γ → ∀ d : TransportDirection,
    ∃ w : Point → ℝ≥0∞, Measurable w ∧
      (∫⁻ z, w z) ≤ ENNReal.ofReal ((A * (t + γ ^ 2) * p + C) * P.waste) ∧
      WidthCost P δ γ d p w := by
  obtain ⟨K,pk,lines⟩ := packing_lines
  obtain ⟨J,pj,errors⟩ := raw_total
  refine ⟨24 * K,4 * J,by positivity,by positivity,?_⟩
  intro n L δ t γ p P hl hp hs pg nt sep np single d
  let tile := P.pinwheelCompletion
  have hd := P.pinwheelCompletion_disjoint hl hl
  have st : Typical.Separated tile δ 1 0 0 0 :=
    fun i => ⟨(single.2.2 i).elim (fun h => h.trans (single.2.1.trans single.1))
      (fun h => h.trans_le single.1),.inr (by simpa using (tile i).inclination_nonneg)⟩
  have small : δ ≤ 1 / 2 := by linarith [pi_lt_four]
  have rawBound (z) : raw P.tile z ∈ Icc 0 t ∨ raw P.tile z = γ := by
    unfold raw
    by_cases hit : ∃ i, z ∈ (P.tile i).openTile
    · obtain ⟨i,hi⟩ := hit
      rw [tileField_of_mem P.tile P.disjoint _ hi]
      exact (single.2.2 (.inl i)).imp_left fun h => ⟨(P.tile i).inclination_nonneg,h⟩
    rw [tileField_of_outside _ _ (not_exists.mp hit)]
    exact .inl ⟨le_rfl,nt⟩
  have sm (z) : |signedField tile δ z| ∈ Icc 0 (1 / 2 : ℝ) :=
    ⟨abs_nonneg _,(signed_bound hd hp _).trans small⟩
  let e := fun z => ENNReal.ofReal |(|signedField tile δ z| - raw P.tile z)|
  have me : Measurable e := ((contDiff_signedField tile hd hp).continuous.abs.measurable.sub
    (measurable_tileField _ P.disjoint _)).norm.ennreal_ofReal
  let c := 4 * (t + γ ^ 2)
  have nc : 0 ≤ c := by unfold c; positivity
  obtain ⟨w,mw,total,ctrl,_⟩ := lines P hl hp hs d
  let V := Function.uncurry (lineError w (3 * p))
  have mv : Measurable V := line_measurable mw _
  let Q := fun z => ENNReal.ofReal c * V z
  let E := fun z => ENNReal.ofReal 4 * e (d.physical z)
  have mq : Measurable Q := measurable_const.mul mv
  have mE : Measurable E := measurable_const.mul (me.comp d.physical.continuous.measurable)
  refine ⟨fun z => Q z + E z,mq.add mE,?_,?_⟩
  · have av : (∫⁻ z, V z) = ENNReal.ofReal (2 * (3*p)) * ∫⁻ z, w z := by
      rw [Measure.volume_eq_prod,lintegral_prod_symm _ mv.aemeasurable,← Measure.volume_eq_prod]
      simpa only [V,Function.uncurry,add_zero] using line_total mw (by positivity : 0 ≤ 3*p) 0
    rw [lintegral_add_left mq]
    unfold Q E
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,av,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,d.lintegral_physical]
    refine (add_le_add (mul_le_mul_right (mul_le_mul_right total _) _)
      (mul_le_mul_right (errors P hl hp hs st) _)).trans ?_
    have nw := P.waste_nonneg hl hl
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul nc,
      ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact le_of_eq (congrArg ENNReal.ofReal (by unfold c; ring))
  intro a b u near
  rw [abs_sub_comm] at near
  have var := (ctrl a b u).trans (in_line near)
  rw [abs_sub_comm] at var
  unfold tile at st
  simp only [magnitude,st.norm hs] at var
  have claim := ENNReal.ofReal_le_ofReal (local_correction pg (single.1.trans small) nt sep
    (rawBound (d.physical (a,u))) (rawBound (d.physical (b,u)))
    (sm (d.physical (a,u))) (sm (d.physical (b,u))))
  simp only [cos_abs] at claim
  apply claim.trans
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul nc]
  simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  exact add_le_add (add_le_add (mul_le_mul_right var _) le_rfl) le_add_self

end SquarePacking.WastedSpace.SharpWaste.Gap
