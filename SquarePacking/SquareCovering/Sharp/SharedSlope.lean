module

public import SquarePacking.SquareCovering.Sharp.MovingWindow
public import SquarePacking.WastedSpace.SharpWaste.SelectedSlope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One signed slope throughout a restarted covering window -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

/-- Compare an anchor fit with every other local fit, in either order in
time. The reference time need not be the launch time. The intercept of
the second fit is unrestricted. -/
theorem shared_slope :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ {n : ℕ} {t : Fin n → UnitSquare} {L δ : ℝ},
      Covers t (rect L L) → 0 ≤ L → n = number ⊤ L → 0 < δ → δ ≤ 1 / 4 →
      ∀ (d : TransportDirection) {s a b l r : ℝ}
        (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s), l + 2 ≤ r →
      let W := fun u => F.position u b - F.position u a
      (∀ u ∈ Icc l r, 3 ≤ W u) →
      let B := Restart.swept F (density t L 200 ∘ d.physical) a b l r
      let err := fun u k σ => ∫ x in Icc (F.position u a) (F.position u b),
        sectionError (tracePhase t L d u) k σ x
      ∀ v ∈ Icc l r, ∀ {c : ℂ}, ‖c‖ = 1 → ∀ σ : ℝ,
        let H := 2 * sectionTilt t L δ d (F.position v a) (F.position v b) v + A * B
        H ≤ δ / 4 → ∀ u ∈ Icc l r, ∀ k : ℂ, ∀ τ : ℝ, W u * |σ - τ| ≤ 1 →
          (W u / 2) ^ 2 * |σ - τ| ≤
            12 * (err v c σ + C * B * (1 + W v * (H + |σ|)) + err u k τ) := by
  obtain ⟨C, A, pc, pa, step⟩ := moving_window
  refine ⟨C, A, pc, pa, ?_⟩
  intro n t L δ c hl opt hp small d s a b l r F time W wide B err v hv k nk σ H cut u hu j τ room
  have size (y) (hy : y ∈ Icc l r) : (rebase F v).position y (F.position v a) + 3 ≤
      (rebase F v).position y (F.position v b) := by
    rw [rebase_position, rebase_position]
    exact (add_comm ..).trans_le (le_sub_iff_add_le.mp (wide y hy))
  have ab : F.position v a ≤ F.position v b := sub_nonneg.mp
    ((by norm_num : (0 : ℝ) ≤ 3).trans (wide v hv))
  have pass := step c hl opt hp small d (rebase F v) ab time hv size
  simp only [rebase_swept, rebase_position] at pass
  obtain ⟨k', nk', move⟩ := (pass cut).2 u hu nk σ
  have half : 0 < W u / 2 := by linarith only [wide u hu]
  have gap : W u / 2 * |σ - τ| ≤ 1 / 2 := by linarith only [room]
  have test := window_slope_bounded (x := F.position u a) half gap nk' j
    (tracePhase t L d u) (trace_measurable ..) (trace_norm c hl opt d u)
  rw [show F.position u a + 2 * (W u / 2) = F.position u b by unfold W; ring] at test
  exact test.trans (mul_le_mul_of_nonneg_left (add_le_add move le_rfl) (by norm_num))

/-- A long interval avoiding the step in the exterior grid has slope zero.
Only its own swept mass appears, with exact constancy at zero mass. -/
theorem long_covering_window :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ {n : ℕ} {t : Fin n → UnitSquare} {L δ : ℝ},
      Covers t (rect L L) → 0 ≤ L → n = number ⊤ L → 0 < δ → δ ≤ 1 / 4 →
      ∀ d : TransportDirection, ∀ᵐ s : ℝ, s ≤ -2 →
      ∀ {a b r : ℝ} (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s),
        a ≤ b → s + 2 ≤ r → (∀ u ∈ Icc s r, F.position u a + 3 ≤ F.position u b) →
        (∀ y ∈ Icc a b, entering L d y = entering L d a) →
        let B := Restart.swept F (density t L 200 ∘ d.physical) a b s r
        A * B ≤ δ / 4 →
        (∀ z ∈ sweptRegion F a b s r, ‖vector t L δ (d.physical z)‖ ≤ A * B) ∧
        ∀ u ∈ Icc s r, ∃ k : ℂ, ‖k‖ = 1 ∧
          (∫ x in Icc (F.position u a) (F.position u b), ‖tracePhase t L d u x - k‖) ≤
            C * B * (1 + (b - a) * (A * B)) := by
  obtain ⟨C, A, pc, pa, step⟩ := moving_window
  refine ⟨C, A, pc, pa, ?_⟩
  intro n t L δ c hl opt hp small d
  filter_upwards [exterior_phases c hl opt d] with s entry
  intro start a b r F ab time wide same B room
  have hs : δ ≤ Real.pi / 8 := by linarith [Real.pi_gt_three]
  have zero : sectionTilt t L δ d a b s = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x _
    rw [(entry_zero t L hp hs d (by linarith : s ≤ -1) x).1, norm_zero]
  have init : (∫ y in Icc a b, sectionError (tracePhase t L d s) (entering L d a) 0 y) = 0 := by
    apply setIntegral_eq_zero_of_ae_eq_zero
    filter_upwards [entry] with y hy hit
    simp [sectionError, tracePhase, sectionPhase, hy.1 start, same y hit, gridPhase_zero]
  have unit : ‖entering L d a‖ = 1 := by
    cases d <;> simp only [entering] <;> split <;> simp
  have pass := step c hl opt hp small d F ab time (left_mem_Icc.mpr (by linarith)) wide
  simp only [zero, mul_zero, zero_add] at pass
  refine ⟨fun z hz => ((pass room).1 z hz).1, ?_⟩
  intro u hu
  obtain ⟨k, nk, close⟩ := (pass room).2 u hu unit 0
  rw [init, zero_add, abs_zero, add_zero] at close
  exact ⟨k, nk, by simpa only [sectionError, sectionPhase, mul_zero, gridPhase_zero,
    mul_one] using close⟩

end SquarePacking.SquareCovering.Sharp
