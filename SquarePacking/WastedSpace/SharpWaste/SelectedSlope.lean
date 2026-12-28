module

public import SquarePacking.WastedSpace.SharpWaste.Anchor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One signed slope for an entire selected piece

Rebasing at any anchor leaves the walls and the physical budget
unchanged. The slope comparison only asks for short fits at the
two endpoints in time. No intermediate section has to be eligible.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem rebase_position {v : Point → ℝ} {s : ℝ} (F : TransverseFlow v s) (t u x : ℝ) :
    (rebase F t).position u (F.position t x) = F.position u x := by
  simp [rebase, F.label_position]

theorem rebase_swept {v : Point → ℝ} {s : ℝ} (F : TransverseFlow v s)
    (w : Point → ℝ) (t a b l r : ℝ) :
    Restart.swept (rebase F t) w (F.position t a) (F.position t b) l r =
      Restart.swept F w a b l r := by
  simp only [Restart.swept, rebase_position]

theorem selected_slope :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ slopeCutoffAngle →
      let v := TransportDirection.vertical.sectionVelocity (capVelocity tile δ)
      ∀ {s a b l r : ℝ} (F : TransverseFlow v s), l + 2 ≤ r →
      let W := fun u => F.position u b - F.position u a
      ∀ {R α e T : ℝ}, (∀ u ∈ Icc l r, 3 ≤ W u ∧ W u ≤ R) →
      ∀ z p : Point, z.2 ∈ Icc l r → p.2 ∈ Icc l r →
      z.1 ∈ Icc (F.position z.2 a) (F.position z.2 b) →
      p.1 ∈ Icc (F.position p.2 a) (F.position p.2 b) →
      ShortFit tile δ R α e z → ShortFit tile δ R α e p →
      ‖capField tile δ z‖ ≤ T * e → ‖capField tile δ p‖ ≤ T * e →
      W p.2 * (T * e) ≤ 1 / 2 →
      let B := Restart.swept F (windowDensity tile) a b l r
      let D := 2 * (W z.2 * ((T + α) * e)) + A * B
      D ≤ δ / 2 →
      (W p.2 / 2) ^ 2 * |signedField tile δ z - signedField tile δ p| ≤
        12 * (2 * ((1 + 12 * Real.pi) * α * e * R ^ 2) +
          C * B * (3 + 2 * Real.pi * W z.2 * (D + T * e))) := by
  obtain ⟨C, A, pc, pa, step⟩ := packing_window
  refine ⟨C, A, pc, pa, ?_⟩
  intro ι tile hd δ hp hs v s a b l r F time W R α e T size z p tz tp hz hi f g uz up low B D cut
  have hs' : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  obtain ⟨bz, tilt, _, c, nc, cz⟩ := f.anchor hd hp hs' hz (size _ tz).2 uz
  obtain ⟨bp, _, _, k, _, kp⟩ := g.anchor hd hp hs' hi (size _ tp).2 up
  have wide (u) (hu : u ∈ Icc l r) : (rebase F z.2).position u (F.position z.2 a) + 3 ≤
      (rebase F z.2).position u (F.position z.2 b) := by
    rw [rebase_position, rebase_position]
    exact (add_comm ..).trans_le (le_sub_iff_add_le.mp (size u hu).1)
  let D' := 2 * anchorTilt tile δ .vertical (F.position z.2 a) (F.position z.2 b) z.2 + A * B
  have bd : D' ≤ D := add_le_add (by gcongr) le_rfl
  have h := step tile hd hp hs .vertical (rebase F z.2) (hz.1.trans hz.2) time tz wide
  simp only [rebase_swept, rebase_position] at h
  obtain ⟨c', nc', move⟩ := h (bd.trans cut) p.2 tp nc (signedField tile δ z)
  have pos := (size p.2 tp).1
  have small : W p.2 / 2 * |signedField tile δ z - signedField tile δ p| ≤ 1 / 2 := by
    have d := (abs_sub _ _).trans (add_le_add bz bp)
    linarith [mul_le_mul_of_nonneg_left d (by linarith : 0 ≤ W p.2)]
  have test := window_slope (x := F.position p.2 a) (by linarith) small nc' k
    _ (measurable_rowCharacter hd p.2) (norm_rowCharacter tile p.2)
  rw [show F.position p.2 a + 2 * (W p.2 / 2) = F.position p.2 b by unfold W; ring] at test
  have nb : 0 ≤ B := swept_nonneg F (fun _ => ENNReal.toReal_nonneg) a b (by linarith)
  have nw : 0 ≤ W z.2 := by linarith [(size z.2 tz).1]
  have err : C * B * (3 + 2 * Real.pi * W z.2 * (D' + |signedField tile δ z|)) ≤
      C * B * (3 + 2 * Real.pi * W z.2 * (D + T * e)) := by gcongr
  apply test.trans
  refine mul_le_mul_of_nonneg_left ((add_le_add (move.trans (add_le_add cz err)) kp).trans_eq ?_)
    (by norm_num)
  ring

end SquarePacking.WastedSpace.SharpWaste
