module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ShortSpans
public import SquarePacking.WastedSpace.SharpWaste.Gap.Surplus
public import SquarePacking.WastedSpace.SharpWaste.Spans.UniformTravel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Keeping both high visits away from the board margins
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real Spans.Joint

variable {n : ℕ} {L x s r δ p a B e τ y l u t D H : ℝ} {P : Packing (Fin n) L L}
    {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s}

/-- Reserve a time interval longer than the entire set of discarded
times, on both sides of the cut. Only a width difference is needed. -/
theorem time_reserve (pa : 0 < a) (px : 0 < x) (pp : 0 < p)
    (h : p * x ^ 6 ≤ 2 * √(2 * a)) (pt : 0 < τ) (lim : 4 * a * τ < t) :
    (1 - cos p) * (τ * x ^ 12) < t := by
  have w := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow (2 : ℝ),Real.sq_sqrt (by positivity)] at w
  have hi : (1 - cos p) * x ^ 12 ≤ 4 * a := by
    linarith only [w,mul_le_mul_of_nonneg_right (one_sub_sq_div_two_le_cos (x := p))
      (by positivity : 0 ≤ x ^ 12)]
  linarith only [mul_le_mul_of_nonneg_right hi pt.le,lim]

/-- The two short sets, the uncontrolled leaves and the two board
margins are charged together in sample coordinates. -/
theorem reserve_both {U : Set ℝ} (hl : 0 ≤ l) (hu : u ≤ L) (hd : 0 ≤ D)
    (border : 4 * D ≤ H) (travel : ∀ t z, |F.position t z - z| ≤ D)
    (start : s ≤ -5) (short : ShortSpans P δ p x y l u t e d)
    (size : t * (u - l) + e * x ^ 24 ≤ H) (lim : (1 - cos p) * τ < t)
    (cu : volume U ≤ ENNReal.ofReal H) :
    ∃ V : Set ℝ, MeasurableSet V ∧ volume V ≤ ENNReal.ofReal (4 * H) ∧
      ∀ z ∈ Icc l u, z ∉ V → z ∈ Icc 0 L ∧ z ∉ U ∧
        (∀ b ∈ Icc 0 L, move F y b z ∈ Icc 0 L) ∧
        ∀ right, τ < spanWidth P d F p y right z := by
  let A := fun right => {z ∈ Icc l u | (1 - cos p) * spanWidth P d F p y right z < t}
  let M := Icc 0 (2 * D) ∪ Icc (L - 2 * D) L
  have cm : volume M ≤ ENNReal.ofReal H := by
    apply (measure_union_le ..).trans
    rw [volume_Icc,volume_Icc,← ENNReal.ofReal_add (by linarith) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have w (right) : volume (A right) ≤ ENNReal.ofReal H :=
    (short F start right).trans (ENNReal.ofReal_le_ofReal size)
  let Z := (U ∪ M) ∪ (A false ∪ A true)
  refine ⟨toMeasurable volume Z,measurableSet_toMeasurable ..,?_,?_⟩
  · rw [measure_toMeasurable]
    apply (measure_union_le ..).trans
    apply (add_le_add ((measure_union_le ..).trans (add_le_add cu cm))
      ((measure_union_le ..).trans (add_le_add (w false) (w true)))).trans
    have h : 0 ≤ H := by linarith
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  intro z hz out
  have o : z ∉ Z := fun m => out (subset_toMeasurable volume Z m)
  have pz := hl.trans hz.1
  have sz := hz.2.trans hu
  refine ⟨⟨pz,sz⟩,fun m => o (.inl (.inl m)),?_,?_⟩
  · intro b _
    have lo : 2 * D < z := lt_of_not_ge fun h => o (.inl (.inr (.inl ⟨pz,h⟩)))
    have hi : z < L - 2 * D := lt_of_not_ge fun h => o (.inl (.inr (.inr ⟨h,sz⟩)))
    have eq : F.position y (F.label (z,y)) = z := F.position_label (z,y)
    have left := travel y (F.label (z,y))
    rw [eq] at left
    have right := travel b (F.label (z,y))
    unfold move
    exact ⟨by linarith [(abs_le.mp left).1,(abs_le.mp right).1,(abs_le.mp left).2],
      by linarith [(abs_le.mp left).1,(abs_le.mp right).2]⟩
  intro right
  apply lt_of_not_ge
  intro h
  have bad : z ∈ A right := ⟨hz,lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (cos_le_one _))) lim⟩
  cases right
  · exact o (.inr (.inl bad))
  exact o (.inr (.inr bad))

end SquarePacking.WastedSpace.SharpWaste.Gap
