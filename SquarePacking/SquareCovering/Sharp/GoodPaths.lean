module

public import SquarePacking.SquareCovering.Sharp.PathSpacing
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Flat boxes and stable spacing on one set of trajectories -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {x : ℝ}

private theorem path_error (hx : 1 ≤ x) {C : ℝ} (nc : 0 ≤ C) :
    flatError C (x ^ 25) (1 / x ^ 17) (x ^ 3) + 2 * x ^ 3 ≤
      (8 + 4 * (1 + 2 * Real.pi * (C + 4)) + 2) * x ^ 45 := by
  have px : 0 < x := by linarith
  calc
    _ = 8 * x ^ 45 + 4 * (x ^ 33 + 2 * Real.pi * (C * x ^ 36 + 4 * x ^ 41)) + 2 * x ^ 3 := by
      unfold flatError
      field_simp
      ring
    _ ≤ 8 * x ^ 45 + 4 * (x ^ 45 + 2 * Real.pi * (C * x ^ 45 + 4 * x ^ 45)) + 2 * x ^ 45 := by
      have aux {a b c : ℝ} (n : 0 ≤ a) (le : b ≤ c) := mul_le_mul_of_nonneg_left le n
      exact add_le_add (add_le_add le_rfl (aux (by norm_num) (add_le_add
        (power_mono hx (by decide)) (aux (by positivity) (add_le_add
          (aux nc (power_mono hx (by decide)))
          (aux (by norm_num) (power_mono hx (by decide))))))))
        (aux (by norm_num) (power_mono hx (by decide)))
    _ = _ := by ring

/-- Use e = x⁻²⁴. The box is larger than every fixed multiple of 1/e for
large x. After multiplication by e² its error is at most C/x³. Spacing
is controlled at the much larger observation scale 1/e², in either order
of the sections. All bounds use the same exceptional labels. -/
theorem good_paths :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L x δ : ℝ},
      Covers t (rect L L) → 0 ≤ L → n = number ⊤ L →
      5 ≤ x → 0 < δ → δ ≤ 1 / 4 → 1 / x ^ 17 ≤ δ / 4 →
      ∀ d : TransportDirection, ∀ᵐ s : ℝ, s ≤ -2 → ∀ r ≥ s,
      ∀ F : TransverseFlow (d.sectionVelocity (speed t L δ)) s,
      let E := transportFactor * (n - L ^ 2 : ℝ)
      ∃ (D : ℝ → ℝ) (U : Set ℝ), TransportBound t L δ (1 / x ^ 17) d F r D ∧
        (∫ y, D y) ≤ E ∧ MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (8 * E * x ^ 23) ∧
        (∀ a ∈ Icc s r, volume (F.position a '' U) ≤ ENNReal.ofReal (9 * E * x ^ 23)) ∧
        ∀ y ∉ U, D y ≤ 1 / x ^ 17 ∧ neighborhoodCost D (x ^ 26) y ≤ x ^ 3 ∧
          (∀ u ∈ Icc s r, ∀ z, |F.position u z - F.position u y| ≤ x ^ 48 →
            ∀ a ∈ Icc s r,
              |(F.position a z - F.position a y) - (F.position u z - F.position u y)| ≤
                2 * x ^ 25) ∧
          (Icc (y - x ^ 26) (y + x ^ 26) ⊆ Icc 0 L → ∀ u : ℝ,
            Icc (u - (x ^ 25 + 1)) (u + (x ^ 25 + 1)) ⊆ Icc s r →
            FlatAt t L d (d.physical (F.position u y, u)) (x ^ 25) (C * x ^ 45)) := by
  obtain ⟨K, pk, ctrl⟩ := mass_control
  have nc := sourceFactor_nonneg pk.le
  refine ⟨8 + 4 * (1 + 2 * Real.pi * (sourceFactor K + 4)) + 2, by positivity, ?_⟩
  intro n t L x δ c hl opt hx hp hd small d
  have ox : 1 ≤ x := by linarith
  have px : 0 < x := by linarith
  have big := one_le_pow₀ ox (n := 25)
  have room : 2 * (x ^ 25 + 1) + x ^ 3 ≤ x ^ 26 := by
    rw [pow_succ x 25]
    linarith only [big, power_mono ox (by decide : 3 ≤ 25),
      mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ x ^ 25)]
  have ph : 0 < 1 / x ^ 17 := by positivity
  have h := ctrl hl c
  have cv := (flow c hl h hp (by linarith [Real.pi_gt_three]) d).1
  filter_upwards [entry_budget_ae c hl opt hp hd ph small d] with s init
  intro hs r hr F E
  obtain ⟨D, budget, entry, cost⟩ := init hs r hr F
  obtain ⟨U, mu, size, image, good⟩ := two_neighborhoods budget cv ox rfl cost
  refine ⟨D, U, budget, cost, mu, size, image, ?_⟩
  intro y hy
  obtain ⟨dy, near, spacing⟩ := good y hy
  refine ⟨dy, near, spacing, ?_⟩
  intro inside u times
  obtain ⟨b, test⟩ := moving_box c hl opt pk.le h hp hd ph small budget entry
    (by positivity) (by positivity) room inside times near
  exact ⟨b, test.trans (path_error ox nc)⟩

end SquarePacking.SquareCovering.Sharp
