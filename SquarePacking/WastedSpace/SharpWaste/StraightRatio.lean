module

public import SquarePacking.WastedSpace.SharpWaste.MiddleColumns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both middle-scale phase increments on straight columns

With L = x³⁰ the excluded width is O(x²⁹). On a remaining
column one set of heights of length at most x²¹ works for
both signs. The natural height scale here is x²⁴.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem straight_ratio (M α : ℝ) (hm : 1 ≤ M) (ha : 0 < α) (ha' : α ≤ 1 / 4) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧ ∀ {x : ℝ}, X ≤ x → ∀ {n : ℕ}
      (P : Packing (Fin n) (x ^ 30) (x ^ 30)), P.waste ≤ M * x ^ 18 →
      ∀ {δ h : ℝ}, 1 / x ^ 7 ≤ δ / 2 → δ ≤ slopeCutoffAngle → |h| ≤ x ^ 12 →
      let d := 1 / x ^ 12
      let tile := P.pinwheelCompletion
      ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (K * x ^ 29) ∧
      ∀ a ∈ Icc 0 (x ^ 30), a ∉ U →
        ∃ V : Set ℝ, MeasurableSet V ∧ volume V ≤ ENNReal.ofReal (x ^ 21) ∧
        ∀ y ∈ Icc 0 (x ^ 30), y ∉ V → ∀ {T : ℝ}, (T + α) * d ≤ δ / 2 →
          ‖capField tile δ (a, y)‖ ∈ Icc (3 * α * d) (T * d) →
          ∀ s ∈ ({h, -h} : Set ℝ),
          shiftResidual (horizontalCharacter tile) s (signedField tile δ) (a, y) ≤
            1 / x ^ 3 + 2 * Real.pi * T ^ 2 * d := by
  obtain ⟨K, X, pk, px, flat⟩ := middle_columns M α hm ha
  obtain ⟨C, pc, ratio⟩ := column_ratio
  have pm : 0 < M := by linarith
  refine ⟨K + C * M / α, X, by positivity, px, ?_⟩
  intro x large n P he δ h hh hs shift d tile
  have hx := px.trans large
  have xp : 0 < x := by linarith
  have hp : 0 < δ := by linarith [show 0 < 1 / x ^ 7 by positivity]
  have hs' : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  obtain ⟨U, mu, cost, good⟩ := flat large P he hh hs
  have pd : 0 < d := by unfold d; positivity
  have sd : d ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ hx)
  have st : 1 / x ^ 3 ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ hx)
  have ps : |h| ≤ 1 / d := by simpa [d] using shift
  have height : 0 < x ^ 21 := by positivity
  obtain ⟨W, mw, size, ctrl⟩ := ratio P (by positivity) pd sd ha ha' hp hs'
    (by positivity) st ps height
  have width : volume W ≤ ENNReal.ofReal (C * M / α * x ^ 29) := by
    have calc' : C * P.waste / (1 / x ^ 3 * α * d ^ 2) / x ^ 21 ≤ C * M / α * x ^ 29 := by
      calc
        _ ≤ C * (M * x ^ 18) / (1 / x ^ 3 * α * d ^ 2) / x ^ 21 := by gcongr
        _ = C * M / α * x ^ 24 := by unfold d; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide : 24 ≤ 29))
          (by positivity)
    apply le_trans _ (ENNReal.ofReal_le_ofReal calc')
    rw [ENNReal.ofReal_div_of_pos height]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr height).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr size
  refine ⟨U ∪ W, mu.union mw, ?_, ?_⟩
  · rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (measure_union_le ..).trans (add_le_add cost width)
  intro a aa out
  obtain ⟨V, mv, mass, fit⟩ := ctrl a (fun h => out (Or.inr h))
  refine ⟨V, mv, mass, ?_⟩
  intro y yy hy T room band
  have box : (a, y) ∈ box 0 (x ^ 30) :=
    ⟨⟨by change 0 - x ^ 30 ≤ a; linarith [aa.1, aa.2],
      by change a ≤ 0 + x ^ 30; linarith [aa.2]⟩,
      ⟨by change 0 - x ^ 30 ≤ y; linarith [yy.1, yy.2],
       by change y ≤ 0 + x ^ 30; linarith [yy.2]⟩⟩
  exact fit y hy box (good a aa (fun h => out (Or.inl h)) y yy) room band

end SquarePacking.WastedSpace.SharpWaste
