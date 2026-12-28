module

public import SquarePacking.WastedSpace.SharpWaste.LongSelection
public import SquarePacking.WastedSpace.SharpWaste.PackingWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The long windows start at zero slope

A retained interval has a constant incoming phase and zero incoming
tilt. Every later section has a uniform estimate in its own budget,
including the case of a vanishing budget.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem Retained.disjoint {ι : Type} {tile : ι → UnitSquare} {v : Point → ℝ} {s : ℝ}
    {F : TransverseFlow v s} {r M e α β a b j k R : ℝ}
    (keep : Retained tile .vertical F r M e α β a b) {z : Point}
    (time : z.2 ∈ Icc s r) (inside : Icc (z.2 - 10 * M / e) (z.2 + 10 * M / e) ⊆ Icc s r)
    (away : ∀ p ∈ box z (M / e), ¬phaseFlat tile .vertical M e α p)
    (trace : Icc (F.position z.2 j) (F.position z.2 k) ⊆ rowSpan z.1 R)
    (short : R + (b - a) + β ≤ M / e) :
    ∀ t, Disjoint (Icc (F.position t j) (F.position t k))
      (Icc (F.position t a) (F.position t b)) := by
  obtain ⟨_, _, width, x, hx, flat⟩ := keep
  intro t
  rw [← section_image, ← section_image]
  apply Set.disjoint_left.mpr
  rintro p ⟨u, hu, rfl⟩ ⟨y, hy, eq⟩
  obtain rfl := (F.bijective t).injective eq
  have mono := (F.strictMono_position z.2).monotone
  have loc := trace ⟨mono hu.1, mono hu.2⟩
  have w := (abs_le.mp (width _ time)).2
  apply away _ _ (flat z.2 inside)
  change (F.position z.2 x, z.2) ∈ box z (M / e)
  have lo := mono hx.1
  have hi := mono hx.2
  have l := mono hy.1
  have h := mono hy.2
  exact ⟨⟨by linarith [loc.1], by linarith [loc.2]⟩,
    ⟨by linarith [loc.1, loc.2], by linarith [loc.1, loc.2]⟩⟩

theorem long_window :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ slopeCutoffAngle → ∀ d : TransportDirection,
      let tile := P.pinwheelCompletion
      let v := d.sectionVelocity (capVelocity tile δ)
      ∀ {s r M e α β a b : ℝ} (F : TransverseFlow v s), s ≤ -1 → s + 2 ≤ r →
      Retained tile d F r M e α β a b → 3 + β ≤ b - a → A * β ≤ δ / 2 →
      let B := Restart.swept F (windowDensity tile ∘ d.physical) a b s r
      (∀ z ∈ sweptRegion F a b s r, ‖capField tile δ (d.physical z)‖ ≤ A * B) ∧
      ∀ t ∈ Icc s r, ∃ c : ℂ, ‖c‖ = 1 ∧
        (∫ x in Icc (F.position t a) (F.position t b), ‖phaseSection tile d t x - c‖) ≤
          C * B * (3 + 2 * Real.pi * (b - a) * (A * B)) := by
  obtain ⟨C, A, pc, pa, step⟩ := packing_window
  obtain ⟨J, pj, tilt⟩ := window_tilt
  refine ⟨C, A + J, pc, by positivity, ?_⟩
  intro n L P hl δ hp hs d tile v s r M e α β a b F start time keep size low B
  have hd := P.pinwheelCompletion_disjoint hl hl
  have hs' : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  have nb : 0 ≤ B := swept_nonneg F (fun _ => ENNReal.toReal_nonneg) a b (by linarith)
  have ub : B ≤ β := keep.2.1
  have ab : a ≤ b := by linarith
  have anchor : s ∈ Icc s r := ⟨le_rfl, by linarith⟩
  have wide (u) (hu : u ∈ Icc s r) : F.position u a + 3 ≤ F.position u b := by
    linarith [(abs_le.mp (keep.2.2.1 u hu)).1]
  have zero : anchorTilt tile δ d a b s = 0 := by
    unfold anchorTilt
    exact setIntegral_eq_zero_of_forall_eq_zero fun x _ => by
      rw [(empty_entry P hl hp hs' d start x).1, norm_zero]
  have inPhase : (∫ x in Icc a b, sectionError (phaseSection tile d s) 1 0 x) = 0 := by
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
      simp [sectionError, sectionPhase, keep.1 x hx, gridPhase_zero]
  constructor
  · intro z hz
    apply (tilt tile hd hp hs' d F ab time anchor wide z hz).1.trans
    rw [zero, mul_zero, zero_add]
    exact mul_le_mul_of_nonneg_right (by linarith) nb
  intro t ht
  have bound : 2 * anchorTilt tile δ d a b s + A * B ≤ (A + J) * B := by
    rw [zero]
    linarith [mul_nonneg pj.le nb]
  have cut := bound.trans ((mul_le_mul_of_nonneg_left ub (by positivity : 0 ≤ A + J)).trans low)
  obtain ⟨c, hc, h⟩ := step tile hd hp hs d F ab time anchor wide cut t ht (norm_one) 0
  refine ⟨c, hc, ?_⟩
  rw [inPhase, zero_add, abs_zero, add_zero] at h
  have cmp := h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left bound (by have := sub_nonneg.mpr ab; positivity)))
    (mul_nonneg pc.le nb))
  simpa only [sectionError, sectionPhase, mul_zero, gridPhase_zero, mul_one] using cmp

end SquarePacking.WastedSpace.SharpWaste
