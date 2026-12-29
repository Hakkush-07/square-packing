module

public import SquarePacking.Deficiency.WallEndpoints.Selection
public import SquarePacking.WastedSpace.SharpWaste.Spans.SafeMarginal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Paths with a controlled neighborhood of starting heights

The displacement is specified at the sampled section, independently
of the incoming section. The same exclusion works for either sign. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallEndpoints

open WastedSpace.SharpWaste

open Spans

variable {n : ℕ} {L δ l r y p u Y α : ℝ} {P : Packing (Fin n) L L}
    {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) l}
    {D : ℝ → ℝ}

def Good (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) l)
    (D : ℝ → ℝ) (r y p u Y α z : ℝ) :=
  Safe F D y p u (p * u) z ∧
  ∀ t, Icc (t - 10 * Y / u ^ 2) (t + 10 * Y / u ^ 2) ⊆ Icc l r →
    transverseFlat P (across d) Y (u ^ 2) α (t, move F y t z)

theorem Good.spacing {z h t : ℝ} (good : Good F D r y p u Y α z)
    (budget : EntryBudget P.pinwheelCompletion δ d F r D)
    (hv : ContDiff ℝ 1 (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)))
    (hy : y ∈ Icc l r) (pp : 0 < p) (su : u ≤ 1 / 2) (ph : |h| ≤ p) (ht : t ∈ Icc l r) :
    |move F y t (z + h) - move F y t z - h| ≤ 2 * (p * u) ∧
    |move F y t (z + h) - move F y t z| ≤ 2 * p := by
  have small : p * u ≤ p := by nlinarith
  have b := entry_spacing budget hv hy pp small good.1
    (u := z + h) (by rwa [add_sub_cancel_left]) t ht
  rw [add_sub_cancel_left] at b
  exact ⟨b, by nlinarith [abs_sub_abs_le_abs_sub (move F y t (z + h) - move F y t z) h]⟩

theorem paths (py : 0 < Y) (pa : 0 < α) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L δ l r E u : ℝ} (P : Packing (Fin n) L L),
      0 ≤ L → P.waste ≤ E → 0 < δ → δ ≤ slopeCutoffAngle →
      l ≤ -1 → gridPhase l = 1 → 0 ≤ r →
      0 < u → u ≤ 1 → 1 ≤ E * u → u ≤ δ / 2 →
      ∀ {d : TransportDirection}
        (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) l),
      ∃ D : ℝ → ℝ, EntryBudget P.pinwheelCompletion δ d F r D ∧ (∫ z, D z) ≤ C * E ∧
      ∀ y ∈ Icc l r, ∀ p > (0 : ℝ), ∃ X : Set ℝ, MeasurableSet X ∧
        volume X ≤ ENNReal.ofReal (C * E / u) ∧
        ∀ z ∈ Icc 0 L, z ∉ X → Good F D r y p u Y α z := by
  obtain ⟨A, ha, labels⟩ := label_budget
  obtain ⟨B, hb, pick⟩ := selection py pa
  obtain ⟨_, _, flow⟩ := packing_flow
  refine ⟨6 * A + 2 * B, by positivity, ?_⟩
  intro n L δ l r E u P hl waste hp hs start entry stop pu su size cut d F
  have ne := (P.waste_nonneg hl hl).trans waste
  have sh : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  have hv := (flow _ (P.pinwheelCompletion_disjoint hl hl) hp sh d).1
  obtain ⟨D, budget, mass⟩ := labels P hl hp hs d F start stop
  have price := mass.trans (mul_le_mul_of_nonneg_left waste ha.le)
  refine ⟨D, budget, price.trans (mul_le_mul_of_nonneg_right (by linarith) ne), ?_⟩
  intro y hy p pp
  have room : 1 ≤ (20 * Y + 1) / u ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨U, mu, cu, flat⟩ := pick P hl waste hp hs start entry stop pu su size cut
    zero_lt_one room zero_lt_one F y hy
  obtain ⟨V, mv, cv, safe⟩ := safe_exclusion budget hv hy pp
    (mul_pos pp pu) pu price
  refine ⟨U ∪ V, mu.union mv, (measure_union_le ..).trans ((add_le_add cu cv).trans ?_),
    fun z hz out => ⟨safe z (fun h => out (Or.inr h)),
      (flat z hz (fun h => out (Or.inl h))).flat hl zero_lt_one⟩⟩
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  field_simp
  nlinarith only [mul_le_of_le_one_right (mul_nonneg ha.le ne) su,
    mul_le_of_le_one_right (mul_nonneg hb.le ne) su]

end SquarePacking.Deficiency.WallEndpoints
