module

public import SquarePacking.WastedSpace.SharpWaste.RegularLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Flat vertical character on straight columns

Keep the displacement test separate from the integrated mass on
the entering interval. Both exclusions are independent of height.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem straight_boxes :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ slopeCutoffAngle →
      let tile := P.pinwheelCompletion
      let w := fun p => ‖capField tile δ p‖ + |capVelocity tile δ p|
      Integrable w →
      ∀ {S R B H : ℝ}, 0 < S → 0 < R → 0 < B → 0 < H → H ≤ δ / 2 → R + B ≤ S / 2 →
      let E := A * P.waste
      ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤
        ENNReal.ofReal (E / H + 2 * S * E / B + (∫ p, w p) / (S / 4) + 2 * S) ∧
        ∀ x ∈ Icc 0 L, x ∉ U → ∀ y ∈ Icc 0 L,
        ∃ b : ℂ, (∫ p in box (x, y) R, ‖verticalCharacter tile p - b‖) ≤
          flatError C R H B := by
  obtain ⟨A, C, ha, hc, labels⟩ := regular_labels
  obtain ⟨_, _, flow⟩ := packing_flow
  refine ⟨A, C, ha, hc, ?_⟩
  intro n L P hl δ hp hs tile w iw S R B H ps pr pb ph hh room E
  have hd := P.pinwheelCompletion_disjoint hl hl
  have hs' : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  let v := TransportDirection.vertical.sectionVelocity (capVelocity tile δ)
  obtain ⟨cv, _, existsF⟩ := flow tile hd hp hs' .vertical
  obtain ⟨k, hk⟩ := exists_nat_gt R
  let s : ℝ := ((-(k : ℤ) - 1 : ℤ) : ℝ)
  have start : s ≤ -1 := by unfold s; push_cast; linarith
  have before : s ≤ -R := by unfold s; push_cast; linarith
  have step : gridPhase s = 1 := gridPhase_intCast _
  let r := L + R
  have end' : 0 ≤ r := by unfold r; positivity
  obtain ⟨F⟩ := existsF s
  obtain ⟨Z, mz, cost, _, ctrl⟩ := labels P hl hp hs .vertical F start step end' ps pr pb ph hh
    (by linarith)
  obtain ⟨cm, cf, _⟩ := field_regular hd hp hs'
  have cw : Continuous w := cm.norm.add cf.continuous.abs
  have speed (p) : |v p| ≤ w p := by
    change |-capVelocity tile δ p| ≤ _
    rw [abs_neg]
    exact le_add_of_nonneg_left (norm_nonneg _)
  obtain ⟨V, mv, travel, move⟩ := discard_travel F cv cw speed iw (by linarith : s ≤ r) ps
  let M := Icc 0 S ∪ Icc (L - S) L
  have m : volume M ≤ ENNReal.ofReal (2 * S) := by
    apply (measure_union_le ..).trans
    rw [Real.volume_Icc, Real.volume_Icc, sub_zero, sub_sub_cancel,
      ← ENNReal.ofReal_add ps.le ps.le, two_mul]
  have pos : 0 ≤ E := mul_nonneg ha.le (P.waste_nonneg hl hl)
  have nw : 0 ≤ ∫ p, w p := integral_nonneg fun _ => add_nonneg (norm_nonneg _) (abs_nonneg _)
  refine ⟨Z ∪ V ∪ M, (mz.union mv).union (measurableSet_Icc.union measurableSet_Icc), ?_, ?_⟩
  · rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (measure_union_le ..).trans (add_le_add
      ((measure_union_le ..).trans (add_le_add cost travel)) m)
  intro x hx good y hy
  obtain ⟨jac, fit⟩ := ctrl x (fun h => good (Or.inl (Or.inl h)))
  have inside : Icc (x - S) (x + S) ⊆ Icc 0 L := by
    apply Icc_subset_Icc
    · by_contra! h
      exact good (Or.inr (Or.inl ⟨hx.1, by linarith⟩))
    · by_contra! h
      exact good (Or.inr (Or.inr ⟨by linarith, hx.2⟩))
  have times : Icc (y - R) (y + R) ⊆ Icc s r :=
    Icc_subset_Icc (by linarith [hy.1]) (add_le_add hy.2 le_rfl)
  apply fit y times inside x
  right
  intro t ht
  have low (u) (hu : u ∈ Icc s r) : 1 / 2 ≤ F.jacobian u x := by
    linarith [(abs_le.mp (jac u hu)).1, Real.pi_le_four]
  have h := move x (fun h => good (Or.inl (Or.inr h))) low t (times ht)
  linarith

end SquarePacking.WastedSpace.SharpWaste
