module

public import SquarePacking.WastedSpace.Transition.Cells
public import SquarePacking.WastedSpace.Transition.Freezing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The simultaneous slit estimate before removing cells near higher inclinations -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open TiltScales

variable {k n : ℕ} {r d t : ℝ} {a b : ℝ → ℝ}

/-- Only low tilts whose centers see a positive mask enter the leading term. -/
def maskedEnergy (P : Packing (Fin n) (k + r) (k + r)) (t : ℝ) (a b : ℝ → ℝ) :=
  ∑ i, if (P.tile i).inclination < t ∧
    (0 < a (P.tile i).center.2 ∨ 0 < b (P.tile i).center.1)
    then (P.tile i).inclination ^ 2 else 0

def slitHoles (P : Packing (Fin n) (k + r) (k + r)) (t : ℝ) (a b : ℝ → ℝ) :=
  P.uncovered ∩ (active r a b ∩ lowCells P t)

theorem measurable_slitHoles (P : Packing (Fin n) (k + r) (k + r)) (t : ℝ)
    (ha : Mask d a) (hb : Mask d b) (hd : 0 ≤ d) : MeasurableSet (slitHoles P t a b) := by
  have mu : MeasurableSet P.uncovered := (measurableSet_Icc.prod measurableSet_Icc).diff
    (MeasurableSet.iUnion fun i => (P.tile i).isClosed_closedTile.measurableSet)
  exact mu.inter ((measurable_test ha hb hd _).2.inter (measurable_lowCells P t))

private theorem tiles (ha : Mask d a) (hb : Mask d b) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (hu : r ≤ 1 / 2) (ht : 0 < t) (P : Packing (Fin n) (k + r) (k + r)) :
    (∑ i, (1 - tiltCutoff t (P.tile i)) * ∫ z in (P.tile i).closedTile, slitTest r a b z) ≤
      8 * r * maskedEnergy P t a b + 36 * d * (P.angularEnergy + n * r ^ 2) := by
  have single (q : UnitSquare) :
      (1 - tiltCutoff t q) * (∫ z in q.closedTile, slitTest r a b z) ≤
        8 * r * (if q.inclination < t ∧ (0 < a q.center.2 ∨ 0 < b q.center.1)
          then q.inclination ^ 2 else 0) + 36 * d * (q.inclination ^ 2 + r ^ 2) := by
    by_cases tilt : q.inclination < t
    · have h := tiltCutoff_mem ht q
      have e := mul_le_mul_of_nonneg_left (variable_tile ha hb hd hr hu q) (sub_nonneg.mpr h.2)
      apply e.trans
      simp only [tilt, true_and]
      split <;> try rw [mul_zero (8 * r)]
      all_goals
        exact mul_le_of_le_one_left (by positivity) (sub_le_self _ h.1)
    simp only [tilt, false_and, ↓reduceIte, tiltCutoff,
      min_eq_left ((one_le_div ht).mpr (le_of_not_gt tilt)), sub_self, zero_mul, mul_zero, zero_add]
    positivity
  apply le_trans (Finset.sum_le_sum fun i _ => single (P.tile i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, maskedEnergy, Packing.angularEnergy, le_refl]

/-- Finite error in the joint estimate. The second term comes from
freezing both masks, the third from inclination changes within cells.
The last two are the complete-cell and board cancellation errors. -/
def slitError (P : Packing (Fin n) (k + r) (k + r)) (D d t : ℝ) (a b : ℝ → ℝ) :=
  8 * r * maskedEnergy P t a b + 36 * d * (P.angularEnergy + n * r ^ 2) +
    D * (6 * r) * P.waste / t + ((k : ℝ) + 1) ^ 2 * (2 * r * d) ^ 2 +
    ((k : ℝ) * (2 * r * d) + r) ^ 2

/-- Both directions force holes in a *single* measurable set. The test
and cutoff are shared by the two directions, even on the boundary cells.
No asymptotic assumptions or orientation restrictions are required. -/
theorem slit_charge :
    ∃ D > (0 : ℝ), ∀ {k n : ℕ} {r d t : ℝ} {a b : ℝ → ℝ},
      0 ≤ r → r ≤ 1 / 2 → 0 ≤ d → 0 < t → Mask d a → Mask d b →
      ∀ P : Packing (Fin n) (k + r) (k + r),
      r * ((∫ u in Icc 0 (k + r), a u) + ∫ u in Icc 0 (k + r), b u) ≤
        volume.real (slitHoles P t a b) + slitError P D d t a b := by
  obtain ⟨D,pos,cut⟩ := localize
  refine ⟨D,pos,?_⟩
  intro k n r d t a b hr hu hd ht ha hb P
  let G := integerGrid (k + 1) (k + 1)
  let F := slitTest r a b
  have grid (i : Fin (k + 1) × Fin (k + 1)) :
      (∫ z in (G.tile i).closedTile, |F z|) ≤ 6 * r ∧
      |∫ z in (G.tile i).closedTile, F z| ≤ (2 * r * d) ^ 2 := by
    let j : ℤ × ℤ := (i.1.val, i.2.val)
    change (∫ z in (gridSquare j).closedTile, |F z|) ≤ 6 * r ∧
      |∫ z in (gridSquare j).closedTile, F z| ≤ _
    rw [gridSquare_closed]
    exact cell ha hb hd hr hu _ _
  have total : (∑ i, |∫ z in (G.tile i).closedTile, F z|) ≤
      ((k : ℝ) + 1) ^ 2 * (2 * r * d) ^ 2 := by
    apply le_trans (Finset.sum_le_sum fun i _ => (grid i).2)
    simp [sq, mul_assoc]
  obtain ⟨mf,ms⟩ := measurable_test ha hb hd r
  have bound (z : Point) : |F z| ≤ 3 :=
    (test_abs ha hb hu z).trans (by linarith only [signal_abs hu z.1, signal_abs hu z.2])
  have base := cut hr (by linarith) ht P F _ mf ms ⟨3,bound⟩
    (test_le_union ha.range hb.range hr hu) (by positivity : 0 ≤ 6 * r) (fun i => (grid i).1)
  unfold F at base
  unfold F G at total
  unfold slitHoles slitError
  linarith only [base, total, board ha hb hd hr hu k, tiles ha hb hd hr hu ht P]

end SquarePacking.WastedSpace.Transition
