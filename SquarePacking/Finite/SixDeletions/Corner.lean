module

public import SquarePacking.Finite.SixDeletions.Views
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparing a corner with the uncorrected side-15 window

The remainder in the opposite corner can only help. In a 76 by 76
window only the line at 7 can lose mass in each orientation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite.SixDeletions

namespace Layout

variable {a b : ℕ} {D : Data}

theorem edge_near {n i : ℕ} (hn : 140 ≤ n) (hi : i < 68) : edge n i = i := by
  unfold edge
  omega

private theorem corner_entry (D : Data) (ha : 14 ≤ a) (hb : 14 ≤ b)
    {p j : ℕ} (hp : p < 76) (hj : j < 76) :
    D.corner p j ≤ D.board a b p j + (if p = 70 then D.refundAt j else 0) := by
  let x := edge (10 * a) j
  let y := edge (10 * b + 1) p
  have hx (h : j < 68) : x = j := edge_near (by omega) h
  have hy (h : p < 68) : y = p := edge_near (by omega) h
  have hx' (h : 60 ≤ j) : 60 ≤ x := by unfold x edge; omega
  have hy' (h : 61 ≤ p) : 61 ≤ y := by unfold y edge; omega
  apply Nat.add_le_add_right
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
  · change D.X p j ≤ D.X y x
    by_cases ht : p < 68 ∧ j < 68
    · rw [hx ht.2, hy ht.1]
    · simp [Data.X, ht]
  · change (if 60 ≤ j then D.H p j else 0) ≤ if 60 ≤ x then D.H y j else 0
    split
    · next h =>
        rw [ite_eq_left (hx' h)]
        by_cases small : p < 68
        · rw [hy small]
        · simp [Data.H, show ¬ p < 59 by omega]
    · exact Nat.zero_le _
  · change (if 61 ≤ p then D.V j p else 0) ≤ if 61 ≤ y then D.V x p else 0
    split
    · next h =>
        rw [ite_eq_left (hy' h)]
        by_cases small : j < 68
        · rw [hx small]
        · simp [Data.V, show ¬ j < 58 by omega]
    · exact Nat.zero_le _

private theorem loss_total (h : D.Checked) :
    ∑ p ∈ Finset.range 76, ∑ j ∈ Finset.range 76,
      (if p = 70 then (D.refundAt j : ℝ) else 0) = (reductions.sum : ℝ) := by
  simp only [← Finset.ite_sum_zero, Finset.sum_ite_eq', Finset.mem_range,
    show 70 < 76 by decide, ↓reduceIte]
  have e : ∑ j ∈ Finset.range 76, D.refundAt j = reductions.sum := by
    have sub : Finset.range 60 ⊆ Finset.range 76 := Finset.range_mono (by decide)
    refine Eq.trans (Finset.sum_subset sub ?_).symm ?_
    · intro i _ hi
      simp [Data.refundAt, Finset.mem_range.mpr.mt hi]
    · refine Eq.trans (Finset.sum_congr rfl ?_) h.loss
      intro i hi
      exact ite_eq_left (Finset.mem_range.mp hi)
  exact_mod_cast e

private theorem corner_value (h : D.Checked) (ha : 14 ≤ a) (hb : 14 ≤ b) (S : Set Point) :
    score 76 76 D.corner S ≤ D.value a b S + reductions.sum := by
  let f (p j : ℕ) := (D.board a b p j : ℝ) * fraction S p j
  have pos (p j) : 0 ≤ f p j := mul_nonneg (Nat.cast_nonneg _) (fraction_nonneg ..)
  have sub : score 76 76 (D.board a b) S ≤ D.value a b S := by
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (show 76 ≤ 10 * b + 1 by omega))
      (fun p _ _ => Finset.sum_nonneg (fun j _ => pos p j)))
    exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (show 76 ≤ 10 * a by omega)) fun j _ _ => pos p j
  refine le_trans ?_ (add_le_add_left sub _)
  rw [← loss_total h, score, score, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have m := corner_entry D ha hb (Finset.mem_range.mp hp) (Finset.mem_range.mp hj)
  have e : (D.corner p j : ℝ) ≤ D.board a b p j + (if p = 70 then (D.refundAt j : ℝ) else 0) := by
    exact_mod_cast m
  refine (mul_le_mul_of_nonneg_right e (fraction_nonneg S p j)).trans ?_
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right (by split <;> positivity) (fraction_le ..))

theorem area_mono {S T : Set Point} (h : volume (T ∩ patch 15 15) ≤ volume (S ∩ patch a b)) :
    volume.real (T ∩ patch 15 15) ≤ volume.real (S ∩ patch a b) :=
  ENNReal.toReal_mono ((measure_mono inter_subset_right).trans_lt
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne h

theorem corner_compare (h : D.Checked) (ha : 14 ≤ a) (hb : 14 ≤ b) (q : UnitSquare)
    (i j : Bool) (hq : q.closedTile ⊆ rect a b)
    (near : ∀ p ∈ q.closedTile, depth a i p.1 < 7.55 ∧ depth b j p.2 < 7.55) :
    ∃ r : UnitSquare, r.closedTile ⊆ rect 15 15 ∧
      r.center = (depth a i q.center.1, depth b j q.center.2) ∧
      D.refs.corner.real r.closedTile ≤ D.price a b q.closedTile + 2 * reductions.sum := by
  let r := turn q a b i j
  have box (p : Point) (hp : p ∈ r.closedTile) :
      p.1 ∈ Ico 0 7.55 ∧ p.2 ∈ Ico 0 7.55 := by
    unfold r at hp
    rw [turn_tile] at hp
    have hh := near _ hp
    have hs := hq hp
    have pos := And.intro (depth_range i hs.1).1 (depth_range j hs.2).1
    simp only [view, Prod.map_fst, Prod.map_snd, depth_twice] at hh pos
    exact ⟨⟨pos.1, hh.1⟩, ⟨pos.2, hh.2⟩⟩
  refine ⟨r, ?_, rfl, ?_⟩
  · intro p hp
    obtain ⟨⟨l, u⟩, ⟨v, w⟩⟩ := box p hp
    exact ⟨⟨l, by linarith⟩, ⟨v, by linarith⟩⟩
  · have ap : (14 : ℝ) ≤ a := by exact_mod_cast ha
    have bp : (14 : ℝ) ≤ b := by exact_mod_cast hb
    have area : volume.real (r.closedTile ∩ patch 15 15) ≤
        volume.real (r.closedTile ∩ patch a b) := by
      apply area_mono
      apply measure_mono
      rintro p ⟨hp, hx, hy⟩
      obtain ⟨⟨_, u⟩, ⟨_, v⟩⟩ := box p hp
      exact ⟨hp, ⟨hx.1, by linarith⟩, ⟨hy.1, by linarith⟩⟩
    rw [← price_turn h q a b i j, D.corner_real r.isClosed_closedTile.measurableSet]
    have e := add_le_add (corner_value h ha hb r.closedTile)
      (corner_value h hb ha (flip r.closedTile))
    change _ ≤ D.price a b r.closedTile + _
    unfold Data.price
    linarith only [e, mul_le_mul_of_nonneg_left area (Nat.cast_nonneg (α := ℝ) scale)]

end Layout

end SquarePacking.Finite.SixDeletions
