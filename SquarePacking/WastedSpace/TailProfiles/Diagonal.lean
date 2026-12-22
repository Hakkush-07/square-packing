module

public import SquarePacking.WastedSpace.TailProfiles.Detector
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The uniform single-scale estimate and the separated budgets -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.TailProfiles

open MeasureTheory Real

/-- The cost of a single band, in the normalization used for summation. -/
def Diagonal (A : ℝ) : Prop :=
  ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L), 0 ≤ L →
    ∀ s : ℝ, 0 < s → s ≤ 1 →
      let E := max 1 P.waste
      s ^ 3 * population P s ≤ A ^ 2 *
        (E / s ^ 3 + E ^ 2 * √s + projection P s * charge P s)


/-- Proposition 3. Large angles and bounded waste only need the crude
angular energy estimate. The localized detector treats the remaining case. -/
theorem diagonal : ∃ A : ℝ, Diagonal A := by
  obtain ⟨C, δ, cp, dp, estimate⟩ := detector
  obtain ⟨N, np, coarse⟩ := exists_realPacking_angularEnergy_bound.{0}
  let η := min δ (1 / 16)
  have hp : 0 < η := by unfold η; positivity
  let B := C + N + N / η ^ 3
  have bp : 0 < B := by unfold B; positivity
  refine ⟨√(16 * B), ?_⟩
  intro a n P ha s sp sm E
  have gp := projection_nonneg P s
  have vp := charge_nonneg P sp
  have ep : 1 ≤ E := le_max_left ..
  let Y := E / s ^ 3 + E ^ 2 * √s + projection P s * charge P s
  have y₁ : E / s ^ 3 ≤ Y :=
    (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have y₂ : E ^ 2 * √s ≤ Y :=
    (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have yp : 0 ≤ Y := le_trans (by positivity) y₁
  have crude : ∑ i, weights P s i ≤ N * P.waste ^ 2 := by
    apply le_trans _ (coarse _ P ha ha)
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (sq_nonneg _)
      (window_range sp (P.tile i).inclination_nonneg).2
  have bound : ∑ i, weights P s i ≤ B * (s * Y) := by
    by_cases hw : 1 ≤ P.waste
    · have eq : E = P.waste := max_eq_right hw
      by_cases small : √s ≤ η
      · have sl : s ≤ 1 / 16 := by
          have := small.trans (show η ≤ 1 / 16 from min_le_right ..)
          nlinarith [sq_sqrt sp.le, sqrt_nonneg s]
        have large : 1 ≤ a := by
          unfold Packing.waste at hw
          nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin n))]
        apply (estimate P large hw sp sl (small.trans (min_le_left ..))).trans
        have eqn : expense P s = s * Y := by
          unfold expense Y charge
          rw [ite_eq_left (by linarith : 2 * s ≤ 1), eq]
          field_simp
        rw [eqn]
        exact mul_le_mul_of_nonneg_right (by unfold B; linarith [show 0 < N / η ^ 3 by positivity])
          (by positivity)
      · have lb := pow_le_pow_left₀ hp.le (not_le.mp small).le 3
        rw [pow_succ (√s), sq_sqrt sp.le] at lb
        apply crude.trans
        rw [← eq]
        have le : η ^ 3 * E ^ 2 ≤ s * Y := by
          apply le_trans (mul_le_mul_of_nonneg_right lb (sq_nonneg E))
          rw [mul_assoc, mul_comm (√s)]
          exact mul_le_mul_of_nonneg_left y₂ sp.le
        calc
          _ = N / η ^ 3 * (η ^ 3 * E ^ 2) := by field_simp
          _ ≤ _ := mul_le_mul (le_add_of_nonneg_left (by positivity)) le (by positivity) bp.le
    · have h := (not_le.mp hw).le
      have le : P.waste ^ 2 ≤ 1 := by nlinarith [P.waste_nonneg ha ha]
      have sy : 1 ≤ s * Y := by
        apply le_trans _ (mul_le_mul_of_nonneg_left y₁ sp.le)
        rw [show s * (E / s ^ 3) = E / s ^ 2 by field_simp]
        exact (one_le_div (by positivity)).mpr ((by nlinarith : s ^ 2 ≤ 1).trans ep)
      apply crude.trans
      exact mul_le_mul (by unfold B; linarith [show 0 < N / η ^ 3 by positivity])
        (le.trans sy) (sq_nonneg _) bp.le
  rw [sq_sqrt (by positivity : 0 ≤ 16 * B)]
  change _ ≤ 16 * B * Y
  apply le_of_mul_le_mul_left _ sp
  linarith only [(selected_mass P sp).trans bound]

theorem localize : ∃ K ≥ 0, Localized K := by
  obtain ⟨A, diag⟩ := diagonal
  obtain ⟨B, bp, h⟩ := projections
  obtain ⟨D, dp', budget⟩ := charge_sum
  have dp := dp'.le
  let K := |A| + (B + D)
  have kp : 0 ≤ K := by unfold K; positivity
  refine ⟨K, kp, ?_⟩
  intro L n P M hl hm hw S sep ok
  have pos (s) (hs : s ∈ S) := (ok s hs).1
  refine ⟨projection P, charge P, ?_, ?_⟩
  · rw [Finset.sum_add_distrib]
    have sum := add_le_add (h P hl S sep pos)
      (budget P hl S sep pos)
    rw [← add_mul] at sum
    exact sum.trans (mul_le_mul (le_add_of_nonneg_left (abs_nonneg A))
      hw (P.waste_nonneg hl hl) kp)
  intro s hs
  have sp := pos s hs
  have gp := projection_nonneg P s
  have tp := charge_nonneg P sp
  have ep : 0 ≤ max 1 P.waste := zero_le_one.trans (le_max_left ..)
  have em : max 1 P.waste ≤ M := max_le hm hw
  refine ⟨gp, tp, (diag P hl s sp (ok s hs).2.1).trans ?_⟩
  have ak : A ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_right (add_nonneg bp dp)) _
  exact mul_le_mul ak (add_le_add (add_le_add
    (div_le_div_of_nonneg_right em (by positivity))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ep em 2) (sqrt_nonneg _))) le_rfl)
    (by positivity) (sq_nonneg _)

end SquarePacking.WastedSpace.TailProfiles
