module

public import SquarePacking.WastedSpace.OrientationThreshold.Pairing
public import SquarePacking.WastedSpace.GridThreshold.Cells
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting exceptional centres in the presence of large inclinations
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.TiltScales

open OrientationThreshold

variable {n : ℕ} {L : ℝ}

/-- Restrict to s, recording both the sums over the retained tiles and
the maximum increase of the uncovered area outside any fixed slits. -/
theorem restrict_tiles (P : Packing (Fin n) L L) (hL : 0 ≤ L) (s : Finset (Fin n)) :
    ∃ Q : Packing (Fin s.card) L L,
      (∀ j, ∃ i ∈ s, Q.tile j = P.tile i) ∧
      (∀ f : UnitSquare → ℝ, (∑ j, f (Q.tile j)) = ∑ i ∈ s, f (P.tile i)) ∧
      ∀ r, AboveInt.nonSlitWaste Q r ≤ AboveInt.nonSlitWaste P r + ((n : ℝ) - s.card) := by
  let e := s.equivFin.symm
  let Q : Packing (Fin s.card) L L := ⟨fun j => P.tile (e j), fun _ => P.contained _,
    fun _ _ h => P.disjoint (fun he => h (e.injective (Subtype.ext he)))⟩
  refine ⟨Q, fun j => ⟨e j, (e j).property, rfl⟩, fun f =>
    (e.sum_comp (fun i => f (P.tile i.val))).trans (s.sum_attach (fun i => f (P.tile i))), ?_⟩
  intro r
  have incl : P.uncovered ⊆ Q.uncovered := fun _ hz =>
    ⟨hz.1, fun h => hz.2 (let ⟨i, hi⟩ := mem_iUnion.mp h; mem_iUnion.mpr ⟨e i, hi⟩)⟩
  have mp : volume P.uncovered ≠ ⊤ := by rw [P.volume_uncovered hL]; exact ENNReal.ofReal_ne_top
  have mq : volume Q.uncovered ≠ ⊤ := by rw [Q.volume_uncovered hL]; exact ENNReal.ofReal_ne_top
  have ms : MeasurableSet (AboveInt.slitSet r) :=
    (measurableSet_lt (measurable_fract.comp measurable_fst) measurable_const).union
      (measurableSet_lt (measurable_fract.comp measurable_snd) measurable_const)
  have sub := measureReal_mono (μ := volume) (inter_subset_inter_left (AboveInt.slitSet r) incl)
    (ne_top_of_le_ne_top mq (measure_mono inter_subset_left))
  have h := measureReal_inter_add_sdiff ms mp
  have g := measureReal_inter_add_sdiff ms mq
  rw [measureReal_def, measureReal_def, measureReal_def, P.volume_uncovered hL,
    ENNReal.toReal_ofReal (P.waste_nonneg hL hL), Packing.waste, Fintype.card_fin] at h
  rw [measureReal_def, measureReal_def, measureReal_def, Q.volume_uncovered hL,
    ENNReal.toReal_ofReal (Q.waste_nonneg hL hL), Packing.waste, Fintype.card_fin] at g
  simp only [AboveInt.nonSlitWaste, measureReal_def] at sub ⊢
  linarith only [sub, h, g]

/-- Each discarded tile has squared inclination greater than 10^(-6).
A cutoff supported below 1/1000 therefore pays for all the discarded area. -/
private theorem omitted (P : Packing (Fin n) L L) (w : Fin n → ℝ)
    (upper : ∀ i, w i ≤ 1) (supp : ∀ i, 1 / 1000 < (P.tile i).inclination → w i = 0) :
    let s := Finset.univ.filter fun i => (P.tile i).inclination ≤ 1 / 1000
    (n : ℝ) - s.card ≤ 1000000 * (P.angularEnergy - cutoffEnergy P w) := by
  intro s
  have step (i) : (1:ℝ) - (if (P.tile i).inclination ≤ 1 / 1000 then 1 else 0) ≤
      1000000 * ((P.tile i).inclination ^ 2 - w i * (P.tile i).inclination ^ 2) := by
    split
    · linarith only [mul_le_of_le_one_left (sq_nonneg (P.tile i).inclination) (upper i)]
    · rename_i h
      rw [supp i (lt_of_not_ge h)]
      linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 1000) (le_of_not_ge h) 2]
  have z := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Finset.sum_boole, ← Finset.mul_sum, s, Packing.angularEnergy,
    cutoffEnergy] using z

/-- Apply the discrete determinant estimate to the retained subpacking.
The cost of removing the remaining tiles is controlled by the discarded
angular energy without any small-angle assumption on the original packing. -/
theorem exceptional_count :
    ∃ K > (0 : ℝ), ∀ {k n : ℕ} {r t : ℝ}, 0 < r → r ≤ 1 / 1000 → t ≤ 1 / 1000 →
      ∀ (P : Packing (Fin n) (k + r) (k + r)) (w : Fin n → ℝ),
      (∀ i, w i ≤ 1) → (∀ i, t < (P.tile i).inclination → w i = 0) →
      let U := cost P r + 1000000 * (P.angularEnergy - cutoffEnergy P w)
      ((exceptionalTiles P t).card : ℝ) ≤ K * (U * (2 * U + P.waste) + P.angularEnergy) := by
  classical
  obtain ⟨K, hK, count⟩ := simultaneous
  refine ⟨K, hK, ?_⟩
  intro k n r t hr small ht P w upper supp U
  have hl : 0 ≤ (k : ℝ) + r := by positivity
  let s := Finset.univ.filter fun i => (P.tile i).inclination ≤ 1 / 1000
  obtain ⟨Q, mem, sum, uncovered⟩ := restrict_tiles P hl s
  have cap (j) : (Q.tile j).inclination ≤ 1 / 1000 := by
    obtain ⟨i, hi, eq⟩ := mem j
    rw [eq]
    exact (Finset.mem_filter.mp hi).2
  have card : ((exceptionalTiles Q t).card : ℝ) = (exceptionalTiles P t).card := by
    let f (q : UnitSquare) : ℝ := if q.inclination ≤ t ∧ ¬ nearGridLine q then 1 else 0
    have matchSum : (∑ i ∈ s, f (P.tile i)) = ∑ i, f (P.tile i) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      exact ite_eq_right (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1.trans ht⟩))
    simpa only [exceptionalTiles, f, Finset.sum_boole] using (sum f).trans matchSum
  have off : offEnergy Q ≤ offEnergy P := by
    let f (q : UnitSquare) : ℝ := if offGridCenter q then q.inclination ^ 2 else 0
    have le : (∑ i ∈ s, f (P.tile i)) ≤ ∑ i, f (P.tile i) :=
      Finset.sum_le_univ_sum_of_nonneg (fun i => by dsimp [f]; split <;> positivity)
    simpa only [offEnergy, Finset.sum_filter, f] using (sum f).le.trans le
  have ang : Q.angularEnergy ≤ P.angularEnergy :=
    (sum (fun q => q.inclination ^ 2)).le.trans
      (Finset.sum_le_univ_sum_of_nonneg (fun i => sq_nonneg _))
  have drop : (n : ℝ) - s.card ≤ 1000000 * (P.angularEnergy - cutoffEnergy P w) :=
    omitted P w upper (fun i h => supp i (ht.trans_lt h))
  have cu : cost Q r ≤ U := by
    unfold U cost
    linarith only [off, uncovered r, drop]
  have wu : Q.waste ≤ P.waste + U := by
    unfold U
    rw [Packing.waste, Packing.waste, Fintype.card_fin, Fintype.card_fin]
    linarith only [drop, cost_nn P r]
  rw [← card]
  apply (count Q hr small cap t).trans
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ang) hK.le
  exact mul_le_mul cu (by linarith only [cu, wu])
    (add_nonneg (cost_nn Q r) (Q.waste_nonneg hl hl)) ((cost_nn Q r).trans cu)

end SquarePacking.WastedSpace.TiltScales
