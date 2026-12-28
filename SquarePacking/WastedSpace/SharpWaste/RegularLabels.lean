module

public import SquarePacking.WastedSpace.SharpWaste.Travel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Regular paths for a prescribed box radius

Work from an integer time before the packing. Each retained label
controls a box around every point of its path. The conclusion also
allows a straight center when the displacement has been bounded.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem regular_labels :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ slopeCutoffAngle → ∀ d : TransportDirection,
      let tile := P.pinwheelCompletion
      let v := d.sectionVelocity (capVelocity tile δ)
      ∀ {s r : ℝ} (F : TransverseFlow v s), s ≤ -1 → gridPhase s = 1 → 0 ≤ r →
      ∀ {S R B H : ℝ}, 0 < S → 0 < R → 0 < B → 0 < H → H ≤ δ / 2 → 2 * R + B ≤ S →
      let E := A * P.waste
      let W := E / H + 2 * S * E / B
      ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal W ∧
        (∀ t ∈ Icc s r, volume (F.position t '' U) ≤ ENNReal.ofReal (W + E)) ∧
        ∀ x ∉ U, (∀ t ∈ Icc s r, |F.jacobian t x - 1| ≤ H) ∧
          ∀ u, Icc (u - R) (u + R) ⊆ Icc s r → Icc (x - S) (x + S) ⊆ Icc 0 L →
          ∀ a, a = F.position u x ∨ (∀ t ∈ Icc (u - R) (u + R),
            |F.position t x - a| + R + B ≤ S) →
          ∃ b : ℂ, (∫ p in box (a, u) R, ‖phaseSection tile d p.2 p.1 - b‖) ≤
            flatError C R H B := by
  obtain ⟨A, ha, labels⟩ := label_budget
  obtain ⟨C, hc, flat⟩ := flat_box
  obtain ⟨_, _, flow⟩ := packing_flow
  refine ⟨A, C, ha, hc, ?_⟩
  intro n L P hl δ hp hs d tile v s r F start step end' S R B H ps pr pb ph hh room E W
  obtain ⟨D, budget, mass⟩ := labels P hl hp hs d F start end'
  obtain ⟨U, mu, cost, ctrl⟩ := select_neighborhoods budget.measurable budget.integrable
    budget.nonneg ps pb ph mass
  have hd := P.pinwheelCompletion_disjoint hl hl
  have hs' : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  have cv : ContDiff ℝ 1 v := (flow tile hd hp hs' d).1
  have ne := P.waste_nonneg hl hl
  have pos : 0 ≤ E := mul_nonneg ha.le ne
  refine ⟨U, mu, cost, ?_, ?_⟩
  · intro t ht
    rw [ENNReal.ofReal_add (by unfold W; positivity) pos]
    exact (budget.image cv mu ht).trans (add_le_add cost (ENNReal.ofReal_le_ofReal mass))
  intro x hx
  obtain ⟨dx, m⟩ := ctrl x hx
  refine ⟨fun t ht => (budget.jac x t ht).trans dx, ?_⟩
  intro u times inside a center
  apply flat P hl hp hs d F budget start step ps pr ph hh dx inside times m
  rcases center with rfl | c
  · intro t ht
    have h := (F.lipschitz_trajectory (L := 1) (fun p => ?_) x).dist_le_mul t u
    · simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
      linarith [(abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩ : |t - u| ≤ R)]
    have low := ((field_regular hd hp hs').2.2 (d.physical p)).2.trans
      (by linarith [Real.pi_le_four] : 2 * δ ≤ 1)
    cases d <;> simpa [v, TransportDirection.sectionVelocity, TransportDirection.physical] using low
  exact c

end SquarePacking.WastedSpace.SharpWaste
