module

public import SquarePacking.WastedSpace.SharpWaste.LongLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Selection of long material intervals

Outside a uniform width on each section, every entering window
containing the corresponding label has small budget, constant
incoming phase and a flat path throughout the interior.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

def Retained {ι : Type} (tile : ι → UnitSquare) (d : TransportDirection)
    {v : Point → ℝ} {s : ℝ} (F : TransverseFlow v s) (r M e α β a b : ℝ) : Prop :=
  (∀ y ∈ Icc a b, phaseSection tile d s y = 1) ∧
  Restart.swept F (windowDensity tile ∘ d.physical) a b s r ≤ β ∧
  (∀ t ∈ Icc s r, |F.position t b - F.position t a - (b - a)| ≤ β) ∧
  ∃ x ∈ Icc a b, ∀ u, Icc (u - 10 * M / e) (u + 10 * M / e) ⊆ Icc s r →
    phaseFlat tile d M e α (d.physical (F.position u x, u))

theorem long_selection :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ slopeCutoffAngle → ∀ d : TransportDirection,
      let tile := P.pinwheelCompletion
      let v := d.sectionVelocity (capVelocity tile δ)
      ∀ {s r : ℝ} (F : TransverseFlow v s), s ≤ -1 → gridPhase s = 1 → 0 ≤ r →
      ∀ {S M e α B H T β : ℝ}, 0 < M → 0 < e → 0 < B → 0 < H → H ≤ δ / 2 →
      0 < T → T ≤ S → 0 < β →
      let R := 10 * M / e
      2 * R + B ≤ S → e ^ 2 * flatError C R H B ≤ α * M ^ 2 →
      let E := A * P.waste
      let W := E / H + 2 * S * E / B + 2 * T * E / β
      ∀ t ∈ Icc s r, ∃ Y : Set ℝ, volume Y ≤ ENNReal.ofReal (W + 2 * S + 3 * E) ∧
        ∀ y ∈ Icc 0 L, y ∉ Y → ∃ x, F.position t x = y ∧
          ∀ a b, x ∈ Icc a b → b - a ≤ T → Retained tile d F r M e α β a b := by
  obtain ⟨A, ha, labels⟩ := label_budget
  obtain ⟨C, hc, flat⟩ := flat_box
  obtain ⟨_, _, flow⟩ := packing_flow
  refine ⟨A, C, ha, hc, ?_⟩
  intro n L P hl δ hp hs d tile v s r F start step end' S M e α B H T β pm pe pb ph hh pt st
    pβ R room err E W t ht
  obtain ⟨D, budget, mass⟩ := labels P hl hp hs d F start end'
  obtain ⟨U, mu, cost, ctrl⟩ := select_neighborhoods budget.measurable budget.integrable
    budget.nonneg (pt.trans_le st) pb ph mass
  have hd := P.pinwheelCompletion_disjoint hl hl
  have hs' : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  have cv : ContDiff ℝ 1 v := (flow tile hd hp hs' d).1
  have ne : 0 ≤ E := mul_nonneg ha.le (P.waste_nonneg hl hl)
  have ps := pt.trans_le st
  have pr : 0 < R := by unfold R; positivity
  obtain ⟨V, mv, size, good⟩ := budget.windows cv pt pβ (ht.1.trans ht.2) mass
  have m : volume (U ∪ V) ≤ ENNReal.ofReal W := by
    unfold W
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (measure_union_le ..).trans (add_le_add cost size)
  obtain ⟨Y, size', keep⟩ := budget.interior (L := L) ps.le ne
    (fun _ h x => (entry_shift P hl hp hs' d F budget h x).trans mass)
    cv mass (mu.union mv) (by unfold W; positivity) m t ht
  refine ⟨Y, size', ?_⟩
  intro y hy out
  obtain ⟨x, hx, eq, inside⟩ := keep y hy out
  obtain ⟨dx, localCost⟩ := ctrl x (fun h => hx (Or.inl h))
  refine ⟨x, eq, ?_⟩
  intro a b h w
  obtain ⟨low, width⟩ := good x (fun h => hx (Or.inr h)) a b h w
  refine ⟨fun y hy => entry_phase P hl d (by linarith : s ≤ 0) step
    (inside ⟨by linarith [h.2, hy.1], by linarith [h.1, hy.2]⟩), low, width, x, h, ?_⟩
  intro u times
  have travel (t) (ht : t ∈ Icc (u - R) (u + R)) :
      |F.position t x - F.position u x| + R + B ≤ S := by
    have h := (F.lipschitz_trajectory (L := 1) (fun p => ?_) x).dist_le_mul t u
    · simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
      linarith [(abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩ : |t - u| ≤ R)]
    have z := ((field_regular hd hp hs').2.2 (d.physical p)).2.trans
      (by linarith [Real.pi_le_four] : 2 * δ ≤ 1)
    cases d <;> simpa [v, TransportDirection.sectionVelocity, TransportDirection.physical] using z
  obtain ⟨c, fit⟩ := flat P hl hp hs d F budget start step ps pr ph hh dx inside times
    localCost travel
  refine ⟨c, ?_⟩
  rw [phase_box]
  exact (mul_le_mul_of_nonneg_left fit (sq_nonneg e)).trans err

end SquarePacking.WastedSpace.SharpWaste
