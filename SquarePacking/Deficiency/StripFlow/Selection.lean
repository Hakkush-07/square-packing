module

public import SquarePacking.Deficiency.StripFlow.Basic
public import SquarePacking.Deficiency.StripFlow.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One exceptional set for all blocks at the chosen scale

Charge the label itself at scale e and its full neighborhood at
scale H e. The two tail bounds have the same order. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.StripFlow

open WastedSpace.SharpWaste

open ColumnPitch StripCover

private theorem trim {C W H e : ℝ} (pc : 0 < C) (nw : 0 ≤ W) (pe : 0 < e)
    (ph : 0 < H) {D : ℝ → ℝ} (md : Measurable D) (ii : Integrable D) (nn : ∀ y, 0 ≤ D y)
    (total : (∫ y, D y) ≤ C * W) (k : ℕ) :
    ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (16 * H + 17 * C * W / e) ∧
      ∀ y ∈ Icc (0 : ℝ) k, y ∉ U →
        Icc (y - 8 * H) (y + 8 * H) ⊆ Icc (0 : ℝ) k ∧
        D y ≤ e ∧ neighborhoodCost D (8 * H) y ≤ H * e := by
  obtain ⟨V, mv, size, ok⟩ := select_neighborhoods md ii nn
    (show 0 < 8 * H by positivity) (mul_pos ph pe) pe total
  let l := Icc (0 : ℝ) (8 * H)
  let r := Icc (k - 8 * H : ℝ) k
  refine ⟨(l ∪ r) ∪ V, (measurableSet_Icc.union measurableSet_Icc).union mv, ?_, ?_⟩
  · apply (measure_union_le ..).trans
    apply (add_le_add (measure_union_le ..) size).trans_eq
    unfold l r
    rw [Real.volume_Icc, Real.volume_Icc, sub_zero, sub_sub_cancel,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  intro y hy out
  have lo : 8 * H < y := lt_of_not_ge fun h => out (.inl (.inl ⟨hy.1, h⟩))
  have hi : y < k - 8 * H := lt_of_not_ge fun h => out (.inl (.inr ⟨h, hy.2⟩))
  exact ⟨Icc_subset_Icc (by linarith) (by linarith), ok y (fun h => out (.inr h))⟩

theorem selection :
    ∃ C > (0 : ℝ), ∀ {n k : ℕ} (P : Packing (Fin n) k k) {H e : ℝ},
      4 ≤ H → 0 < e → e ≤ 1 / 32 → H * e ≤ 1 →
      ∃ (T : Transport P) (U : Set ℝ), MeasurableSet U ∧
        volume U ≤ ENNReal.ofReal (16 * H + C * P.waste / e) ∧
        ∀ y ∈ Icc (0 : ℝ) k, y ∉ U → T.Good y H e ∧
          density P (y - 4 * H) (y + 4 * H) ≤ H * e ∧
          holeArea P (Icc (y - 4 * H) (y + 4 * H)) ≤ H * e := by
  obtain ⟨A, pa, labels⟩ := transport_cost
  obtain ⟨B, pb, physical⟩ := physical_cost
  refine ⟨17 * (A + B), by positivity, ?_⟩
  intro n k P H e h pe se he
  obtain ⟨T, first⟩ := labels P
  obtain ⟨D, md, ii, nd, second, localCost⟩ := physical P
  let M := fun y => T.cost y + D y
  have im : Integrable M := T.budget.integrable.add ii
  have total : (∫ y, M y) ≤ (A + B) * P.waste := by
    unfold M
    rw [integral_add T.budget.integrable ii, add_mul]
    exact add_le_add first second
  have nw := P.waste_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨U, mu, size, ok⟩ := trim (add_pos pa pb) nw pe (by linarith : 0 < H)
    (T.budget.measurable.add md) im (fun y => add_nonneg (T.budget.nonneg y) (nd y)) total k
  refine ⟨T, U, mu, size, ?_⟩
  intro y hy out
  obtain ⟨inside, cheap, cost⟩ := ok y hy out
  have mass : neighborhoodCost T.cost (8 * H) y ≤ H * e :=
    (integral_mono T.budget.integrable.integrableOn im.integrableOn
      (fun z => le_add_of_nonneg_right (nd z))).trans cost
  have fixed : neighborhoodCost D (8 * H) y ≤ H * e :=
    (integral_mono ii.integrableOn im.integrableOn
      (fun z => le_add_of_nonneg_left (T.budget.nonneg z))).trans cost
  have fit : buffer (y - 4 * H) (y + 4 * H) ⊆ Icc (y - 8 * H) (y + 8 * H) :=
    Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨den, holes⟩ := localCost _ _ _ _ fit
  exact ⟨⟨h, se, he, inside, (le_add_of_nonneg_right (nd y)).trans cheap, mass⟩,
    den.trans fixed, holes.trans fixed⟩

end SquarePacking.Deficiency.StripFlow
