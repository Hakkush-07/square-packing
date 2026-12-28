module

public import SquarePacking.WastedSpace.SharpWaste.Gap.MeshSizes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Width twice the prescribed step on most paths
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real

variable {n : ℕ} {L x δ p a r σ B h ε y l u : ℝ} {P : Packing (Fin n) L L}
    {d : TransportDirection} {positive : Bool} {m : ℕ}

/-- Short physical spans at the actual test displacement h, allowing
a full factor of two before the interval approximation. -/
def MeshWidths (P : Packing (Fin n) L L) (δ p y l u h H : ℝ) (d : TransportDirection) :=
  ∀ {s : ℝ} (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s),
    s ≤ -5 → ∀ right : Bool,
    volume {z ∈ Icc l u | spanWidth P d F p y right z < 2 * h} ≤ ENNReal.ofReal H

theorem ClockSection.mesh_widths
    (sec : ClockSection P δ p x a r σ B h ε positive d y l u)
    (hl : 0 ≤ L) (hp : 0 < δ) (cap : δ ≤ slopeCutoffAngle)
    (pa : 0 < a) (hu : r < 1) (px : 0 < x) (pp : 0 < p) (up : p * x ^ 6 ≤ 2 * √(2 * a))
    (pm : 0 < m) (pe : 0 < ε) (one : σ ≤ 1)
    (step : h ∈ Ioc 0 (x ^ 12)) (eq : h * (a / x ^ 12) = 1 / m)
    (small : 8 / (m : ℝ) / 9 + m * ε ≤ 1 / m)
    (ne : (m : ℝ) * ε ≤ (2 * (2 * (1 - r) / a ^ 2 + 1) / m) / 4)
    (big : 72 ≤ 2 * (2 * (1 - r) / a ^ 2 + 1) / m * x ^ 12) :
    ShortSpans P δ p x y l u (8 / m) (2 * (2 * (1 - r) / a ^ 2 + 1) / m) d ∧
    MeshWidths P δ p y l u h (10 * (2 * (1 - r) / a ^ 2 + 1) / m * x ^ 24) d := by
  let S := 2 * (1 - r) / a ^ 2
  have ps : 0 < S := by unfold S; have := sub_pos.mpr hu; positivity
  have pm' : 0 < (m : ℝ) := by exact_mod_cast pm
  have nx : 0 < 2 * (S + 1) / m := by positivity
  have short : ShortSpans P δ p x y l u (8 / m) (2 * (S + 1) / m) d :=
    sec.short (N := 9) (t := 8 / m) hl hp cap pm (by decide) pe nx hu pa one
    (by norm_num only [Nat.cast_ofNat]; exact small) ne
    (by norm_num only [Nat.cast_ofNat]; exact nine_bins ps pm')
    px (by norm_num; exact big) ⟨step.1.le,step.2⟩ eq
  refine ⟨short,?_⟩
  have len := sec.2.2.1.2.2.2.2.2.1
  have size : u - l ≤ (S + 1) * x ^ 24 :=
    (div_le_iff₀ (by positivity)).mp (by unfold S; linarith [(abs_le.mp len).2])
  have rate := pow_le_pow_left₀ (by positivity) up 2
  rw [mul_pow (2 : ℝ),sq_sqrt (by positivity)] at rate
  have coef : 1 - cos p ≤ 4 * (a / x ^ 12) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [rate,mul_le_mul_of_nonneg_right (one_sub_sq_div_two_le_cos (x := p))
      (by positivity : 0 ≤ x ^ 12)]
  intro s F start right
  apply le_trans _ ((short F start right).trans ?_)
  · apply measure_mono
    rintro z ⟨hz,low⟩
    refine ⟨hz,?_⟩
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right coef (spanWidth_nonneg ..))
    apply (mul_lt_mul_of_pos_left low (by positivity : 0 < 4 * (a / x ^ 12))).trans_eq
    rw [show 8 / (m : ℝ) = 8 * (1 / m) by ring,← eq]
    ring
  apply ENNReal.ofReal_le_ofReal
  apply (add_le_add (mul_le_mul_of_nonneg_left size (by positivity : 0 ≤ 8 / (m : ℝ)))
    le_rfl).trans_eq
  change _ = 10 * (S + 1) / m * x ^ 24
  ring

end SquarePacking.WastedSpace.SharpWaste.Gap
