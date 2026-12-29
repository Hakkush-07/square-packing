module

public import SquarePacking.Deficiency.MovingWindows.Combine
public import SquarePacking.Deficiency.MovingWindows.Launch
public import SquarePacking.Deficiency.MovingWindows.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fixed-offset area estimate for moving windows

A single family of long profiles works for every admissible finite
collection of short steps, in both directions and at all cap levels.
The short slab selections disappear before averaging. The short inputs
still require the weighted height comparison on the upper rows. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.MovingWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

/-- The work interval may expand by up to one quarter at either end.
The height comparison is needed only for the possible complete slabs. -/
def ShortInput {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    (Q : Tube tile δ) (K J ρ η κ u v : ℝ) (s : ℝ → ℝ) : Prop :=
  Small Q ρ η K J ∧ Q.l + 2 ≤ u ∧ u ≤ v ∧ v ≤ Q.r - 3 ∧
  ∀ t ∈ Icc (u - 1 / 4) (v + 1 / 4),
    HeightFit Q ρ κ (rowError (Q.tilt K) ρ) t (s (t + 1 / 8))

/-- Finite form of the simultaneous estimate before averaging the
short-step offsets. Taking ε small gives the leading coefficient two
in integrated units, hence four after the W13 normalization. -/
theorem fixed_offsets :
    ∃ K J A Z : ℝ, 0 < K ∧ 0 < J ∧ 0 < A ∧ 0 < Z ∧
    ∀ {ε ξ : ℝ}, 0 < ε → 0 < ξ →
    ∃ τ ρ η κ : ℝ, Accuracy τ ρ η κ ∧ 0 < κ ∧
    ∀ D > (0 : ℝ), ∃ h > (0 : ℝ),
    ∀ {α : Type*} [Fintype α] {n : ℕ} {L δ : ℝ} (P : Packing (Fin n) L L),
      0 ≤ L → 0 < δ → δ ≤ slopeCutoffAngle → δ ≤ ρ * η →
      ∀ Q : α → Tube P.pinwheelCompletion δ, (∀ i, LongInput (Q i) K J A ρ ξ D h) →
      ∀ x y : α → ℝ, (∀ i, (Q i).l + 2 ≤ x i ∧ x i ≤ y i ∧ y i ≤ (Q i).r - 3) →
      ∃ R : α → Work,
        (∀ i, (R i).first ∈ Icc (x i - 1 / 4) (x i) ∧
          (R i).last ∈ Icc (y i) (y i + 1 / 4) ∧
          Selected (Q i) (R i) ρ η (rowError ((Q i).tilt K) ρ)) ∧
        ∀ {β : Type*} [Fintype β] (S : β → Tube P.pinwheelCompletion δ),
          Parallel (Sum.elim Q S) →
          ∀ (u v : β → ℝ) (s : β → ℝ → ℝ),
            (∀ i, ShortInput (S i) K J ρ η κ (u i) (v i) (s i)) →
            ∀ {ν μ : ℝ}, ν ≤ μ → ∀ (cap : ℝ) (a : β → ℝ → ℝ) (j : β → ℝ), (∀ i, j i ≤ 1) →
              (∑ i, bands (Q i) (R i) ν μ) +
                (∑ i, ENNReal.ofReal (j i) * jump (S i) cap (s i) (a i)) ≤
                ENNReal.ofReal ((2 + ε) * P.waste) +
                  ∑ i, remainder (S i) Z (u i) (v i) (j i) (s i) (a i) := by
  obtain ⟨K, J, hk, hj, choose⟩ := select
  obtain ⟨A, ha, launch⟩ := long_fit
  obtain ⟨Z, hz, ends_le⟩ := end_bound
  refine ⟨K, J, A, Z, hk, hj, ha, hz, ?_⟩
  intro ε ξ pe px
  obtain ⟨τ, ρ, η, κ, acc, pk, area⟩ := common pe
  refine ⟨τ, ρ, η, κ, acc, pk, ?_⟩
  intro D pd
  obtain ⟨h, ph, prepare⟩ := launch (J := J) hk acc pk px pd
  refine ⟨h, ph, ?_⟩
  intro α _ n L δ P hl hp hs small Q data x y time
  have hd := P.pinwheelCompletion_disjoint hl hl
  have pi := cutoff acc small
  have pick := choose hd hp pi acc.split (by linarith [acc.narrow, acc.small]) (η := η)
  have long (i) := prepare hd hp hs (Q i) (data i)
  choose R l r work using fun i =>
    pick (Q i) (long i).1 _ _ (time i).1 (time i).2.1 (time i).2.2
  refine ⟨R, fun i => ⟨l i, r i, work i⟩, ?_⟩
  intro β _ S dis u v s short ν μ order cap a j upper
  choose T first last active using fun i =>
    pick (S i) (short i).1 _ _ (short i).2.1 (short i).2.2.1 (short i).2.2.2.1
  let family := Sum.elim Q S
  let ref := Sum.elim (fun _ : α => fun _ : ℝ => (0 : ℝ)) s
  let B := fun i => rowError ((family i).tilt K) ρ
  have chosen : ∀ i, Selected (family i) (Sum.elim R T i) ρ η (B i) := by
    rintro (i | i)
    · exact work i
    exact active i
  have fits : ∀ i, Fits (family i) (Sum.elim R T i) ρ κ (B i) (ref i) := by
    rintro (i | i)
    · exact (long i).2 _ (work i)
    intro t ht
    have inside : t ∈ Icc (T i).first (T i).last :=
      (included_mem ht).2 ⟨by linarith, by linarith⟩
    exact Or.inl ((short i).2.2.2.2 t ⟨(first i).1.trans inside.1, inside.2.trans (last i).2⟩)
  obtain ⟨pay, budget, charge⟩ := area P hl hp small dis chosen ref fits
  refine combine active ?_ budget (fun i => charge (.inl i)) (fun i => charge (.inr i))
    order cap a j upper
  intro i
  have ig := (integral_wasteAt _ ((P.volume_pinwheelCompletion_uncovered hl).trans_ne
    ENNReal.ofReal_ne_top)).1
  obtain ⟨T₀, lu, uv, vr, _⟩ := short i
  apply le_trans _ (ends_le hd ig hp pi (S i) T₀.toBasic (by linarith) uv (by linarith))
  exact add_le_add
    (mul_le_mul_right (eVariationOn.mono _ (Icc_subset_Icc le_rfl (first i).2)) _)
    (mul_le_mul_right (eVariationOn.mono _ (Icc_subset_Icc (last i).1 le_rfl)) _)

end SquarePacking.Deficiency.MovingWindows
