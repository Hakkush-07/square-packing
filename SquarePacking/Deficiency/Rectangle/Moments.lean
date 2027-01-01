module

public import SquarePacking.Deficiency.Rectangle.SmallAngles
public import SquarePacking.Deficiency.Rectangle.Fields
import Mathlib.Tactic.Linarith

/-! # Capped energy including the exterior margins

The small-angle cutoff is imposed only inside the physical rectangle.
Outside, the raw inclination vanishes, so the smoothing error alone
pays for the full field. No area of a boundary strip is charged.
-/

public section

open Set MeasureTheory
open scoped ENNReal
open SquarePacking.WastedSpace.SharpWaste

namespace SquarePacking.Deficiency.Rectangle

private theorem compare_sq {x a D : ℝ} (nx : 0 ≤ x) (sx : x ≤ 1) (nd : 0 ≤ D)
    (le : x ≤ a + D) : x ^ 2 ≤ a ^ 2 + 2 * D := by
  linarith only [sq_nonneg (x - a), mul_le_mul_of_nonneg_left le nx,
    mul_le_mul_of_nonneg_right sx nd]

/-- This includes the ordinary cap q = min(g, s²), and also restriction
of g to any set on which g ≤ s² inside the board. -/
theorem lower_moments :
    ∃ C > (0 : ℝ), ∀ {n k m : ℕ} (P : Packing (Fin m) n k), k ≤ n →
      ∀ {E δ s : ℝ}, P.waste ≤ E → 0 < E → 0 < δ → δ ≤ Real.pi / 8 → 0 < s →
      let g := fun z => ‖capField P.pinwheelCompletion δ z‖
      let B := C * (E ^ 2 * s + E + Real.sqrt k)
      (∑ i, min (P.tile i).inclination (s ^ 2) ^ 2) ≤ B ∧
        ∀ q : Point → ℝ, (∀ z, q z ∈ Icc 0 (g z)) → (∀ z ∈ rect n k, q z ≤ s ^ 2) →
          (∫⁻ z, ENNReal.ofReal (q z ^ 2)) ≤ ENNReal.ofReal B := by
  obtain ⟨A, pa, raw⟩ := capped_energy
  obtain ⟨C, pc, field⟩ := field_majorant
  refine ⟨A + 2 * C, by positivity, ?_⟩
  intro n k m P le E δ s he pe hp hs ps g B
  obtain ⟨r, Q, ext⟩ := square_extension P le
  let w := fun q : UnitSquare => min q.inclination (s ^ 2) ^ 2
  let v := w ∘ P.tile
  have energy : ∑ i, v i ≤ A * (E ^ 2 * s + E + Real.sqrt k) := by
    change ∑ i, w (P.tile i) ≤ _
    rw [← ext.sum w (fun q h => by simp [w, h, min_eq_left (sq_nonneg s)])]
    exact raw ext he pe ps
  have bound : (∑ i, v i) + 2 * (C * E) ≤ B := by
    unfold B
    linarith only [energy, show 0 ≤ C * (E ^ 2 * s + Real.sqrt k) by positivity]
  refine ⟨(le_add_of_nonneg_right (by positivity)).trans bound, ?_⟩
  intro q hq small
  obtain ⟨D, id, nd, cost, cmp⟩ := field Q (Nat.cast_nonneg _)
  let a := fun q : UnitSquare => min q.inclination δ
  have base : cappedTilt Q δ = P.weightDensity (a ∘ P.tile) :=
    ext.density a (fun q h => by simp [a, h, min_eq_left hp.le])
  have regular := field_regular (P.pinwheelCompletion_disjoint
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hp hs
  have upper (z) : q z ^ 2 ≤ P.weightDensity v z + 2 * D z := by
    have one : q z ≤ 1 := (hq z).2.trans ((regular.2.2 z).1.trans
      (by linarith [Real.pi_le_four]))
    have diff := (abs_le.mp (cmp hp hs z).1).2
    rw [base, (ext.fields hp hs).1] at diff
    have near : q z ≤ P.weightDensity (a ∘ P.tile) z + D z :=
      (hq z).2.trans (by unfold g; linarith only [diff])
    by_cases hit : ∃ i, z ∈ (P.tile i).openTile
    · obtain ⟨i, hi⟩ := hit
      rw [P.weightDensity_of_mem _ hi] at near ⊢
      apply compare_sq (hq z).1 one (nd z) (a := min (P.tile i).inclination (s ^ 2))
      rw [← min_add_add_right]
      exact le_min (near.trans (add_le_add_left (min_le_left ..) _))
        ((small z ((P.tile i).openTile_subset_closedTile.trans (P.contained i) hi)).trans
          (le_add_of_nonneg_right (nd z)))
    rw [P.weightDensity_of_outside _ (not_exists.mp hit)] at near ⊢
    simpa only [zero_pow (by decide : 2 ≠ 0)] using compare_sq (hq z).1 one (nd z) near
  have iv := P.integrable_weightDensity v
  have it : Integrable (fun z => P.weightDensity v z + 2 * D z) := iv.add (id.const_mul 2)
  have nn : ∀ z, 0 ≤ P.weightDensity v z + 2 * D z :=
    fun z => (sq_nonneg _).trans (upper z)
  apply (lintegral_mono (fun z => ENNReal.ofReal_le_ofReal (upper z))).trans
  rw [← ofReal_integral_eq_lintegral_ofReal it (ae_of_all _ nn),
    integral_add iv (id.const_mul 2), P.integral_weightDensity, integral_const_mul]
  rw [ext.waste] at cost
  exact ENNReal.ofReal_le_ofReal ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (cost.trans (mul_le_mul_of_nonneg_left he pc.le)) (by norm_num : (0 : ℝ) ≤ 2))).trans bound)

end SquarePacking.Deficiency.Rectangle
