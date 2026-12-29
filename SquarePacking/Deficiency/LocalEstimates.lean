module

public import SquarePacking.Deficiency.LocalEstimates.Capture
public import SquarePacking.Deficiency.LocalEstimates.Primitive
public import SquarePacking.Deficiency.LocalEstimates.Profiles
public import SquarePacking.Deficiency.LocalEstimates.Traces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local estimates for grid deficiency

* `upper_moment` and `lower_moments` bound the tails of the inclination distribution.
* `middle_band` and `strip_energy` select disjoint strips on the two axes.
* `line_restriction`, `signed_columns` and `profile_limits` control their signed traces.
* `straight_primitive` estimates both phases at each section. On an integer
  board `two_wall_phases` gives their distances modulo one with opposite signs.

These estimates apply to a packing on the board. The subsequent ordered
covering argument also requires strict compression.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.LocalEstimates

open SquarePacking.WastedSpace.SharpWaste
open SquarePacking.WastedSpace.SharpWaste.Spans

private theorem phase_distance {x y ε : ℝ} (pe : 0 < ε)
    (near : ENNReal.ofReal ‖gridPhase x - gridPhase y‖ ≤ ENNReal.ofReal ε) :
    integerDistance (x - y) ≤ ε := by
  have le := (ENNReal.ofReal_le_ofReal_iff pe.le).mp near
  have h := (boundaryPhaseDefect_bounds (x - y)).1
  rw [boundaryPhaseDefect, ← mul_one ‖_ - 1‖, ← norm_gridPhase y, ← norm_mul, sub_mul,
    one_mul, ← gridPhase_add, sub_add_cancel] at h
  linarith

/-- Outside a set of width O(E^(3/2) / ε), the nonnegative primitive from
the near wall represents minus the phase, and that from the far wall
represents plus the phase. The exceptional set may depend on the section. -/
theorem two_wall_phases :
    ∃ C > (0 : ℝ), ∀ {n k : ℕ} {δ E ε : ℝ} (P : Packing (Fin n) k k),
      P.waste ≤ E → 1 ≤ E → 1 / Real.sqrt E ≤ δ / 2 → δ ≤ slopeCutoffAngle → 0 < ε →
      ∀ d : TransportDirection, let tile := P.pinwheelCompletion
        let g := magnitude tile δ d
        ∀ t ∈ Icc (0 : ℝ) k, ∃ U : Set ℝ, MeasurableSet U ∧
          volume U ≤ ENNReal.ofReal (C * E * Real.sqrt E / ε) ∧
          ∀ x ∈ Icc (0 : ℝ) k, x ∉ U → ∀ θ, gridPhase θ = phaseSection tile d t x →
            integerDistance (θ + primitive g x (-5) t) ≤ ε ∧
            integerDistance (θ - primitive g x t (k + 5)) ≤ ε := by
  obtain ⟨C, pc, predict⟩ := straight_primitive
  refine ⟨2 * C, by positivity, ?_⟩
  intro n k δ E ε P he large cut hs pe d tile g t ht
  have pos := zero_lt_one.trans_le large
  have ps := Real.sqrt_pos.mpr pos
  obtain ⟨Z, mz, cost, fit⟩ := predict P (Nat.cast_nonneg _) he large (by positivity) cut hs d t ht
  have eq : C * (E / (1 / Real.sqrt E) + (1 / Real.sqrt E) * E ^ 2) =
      2 * C * E * Real.sqrt E / ε * ε := by
    rw [div_mul_cancel₀ _ pe.ne']
    field_simp
    rw [Real.sq_sqrt pos.le]
    ring
  rw [eq] at cost
  obtain ⟨U, mu, size, ok⟩ := width_markov mz pe cost
  refine ⟨U, mu, size, ?_⟩
  intro x hx out θ hθ
  obtain ⟨left, right⟩ := fit x hx
  have one : gridPhase k = 1 := by simpa using gridPhase_intCast (k : ℤ)
  rw [one, one_mul] at right
  have flip : primitive g x (-5) t = -primitive g x t (-5) :=
    intervalIntegral.integral_symm _ _
  rw [flip, ← sub_eq_add_neg]
  constructor
  · apply phase_distance pe
    rw [hθ]
    exact left.trans (ok x out)
  apply phase_distance pe
  rw [hθ]
  exact right.trans (ok x out)

end SquarePacking.Deficiency.LocalEstimates
