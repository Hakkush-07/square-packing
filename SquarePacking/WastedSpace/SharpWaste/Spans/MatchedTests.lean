module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Guaranteed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The remaining tests on two already selected families

The comparison threshold x⁻⁷ lies strictly between the two angle
scales x⁻¹² and x⁻⁶. The family is fixed before adjustment, and all
four spans use the same six charges.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Filter Charging Joint FourAngles

def TestBoard (spec : Specification) (a ε b K J A ρ D h M α B Z x L δ : ℝ) :=
  ∀ {n : ℕ} (P : Packing (Fin n) L L), P.waste ≤ spec.bound * x ^ 18 →
  ∀ (s r : ℝ), s ≤ -10 → L + 10 ≤ r →
  ∀ f : Matched P x s r δ M α (b ^ 3) b K J A ρ (b⁻¹ ^ 4) D h b⁻¹ Z,
    Anchors f B → Guaranteed f (missingPrice spec.bound B (b ^ 3)) →
    ∀ R : Index f → Work, (∀ i, Adjusted (windows f i) (R i)) →
      (∃ η κ, ∀ i, ∃ C H, (windows f i).Ready (R i) ρ η κ C H) →
      (∀ i, (windows f i).total (R i) ≠ ∞) →
    ∀ ν : Index f → Measure ℝ,
      (∀ i, TimeMeasure ((windows f i).value (R i)) (R i).first (R i).last (ν i)) →
      six (windows f) R (long f) (x ^ 2) (1 / x ^ 7) ν / ENNReal.ofReal (x ^ 18) ≤
        ENNReal.ofReal (2 * (P.waste / x ^ 18) + ε) →
      ∀ d, SectionBound (shortSet (windows f) (long f) d) (windows f) R
        ((Z * x ^ 23 + 2 * (3 * x ^ 2)) * (2 * b * (1 / x ^ 6))) →
        spec.test P (windows f) R (long f) (x ^ 2) (1 / x ^ 7) ν d a ε (x ^ 18)

/-- Here only the section and pair estimates remain. Arbitrarily fine
trace accuracy may be requested after the tolerance for the slabs is set. -/
def MatchedTests (a : ℝ) (spec : Specification := usual a)
    (boards : ℕ → ℝ := fun k => k + a) :=
  ∀ ε > (0 : ℝ), ∀ᶠ j : ℕ in atTop,
    ∀ K J A ρ D h : ℝ, 0 < K → 0 < J → 0 < A → 0 < ρ → 0 < D → 0 < h →
    ∀ t > (0 : ℝ), ∃ M α : ℝ, 10 ≤ M ∧ 0 < α ∧ α ≤ t ∧
    ∀ B Z : ℝ, 0 < B → 0 < Z → ∀ᶠ k : ℕ in atTop,
      let L := boards k
      TestBoard spec a ε j K J A ρ D h M α B Z (rootScale L) L (L ^ (-(1 / 20) : ℝ))

/-- The eventual board conclusion in the common budget, before the
stage theorem adjusts the working intervals. -/
def OnBoard (spec : Specification) (a ε u ξ K J A ρ D h δ₀ L E : ℝ) :=
  ∀ {n : ℕ} (P : Packing (Fin n) L L), P.waste / E ≤ spec.bound →
    ∃ (δ : ℝ) (ι : Type) (_ : Fintype ι) (Q : ι → Tube P.pinwheelCompletion δ)
      (l r : ι → ℝ),
      0 < δ ∧ δ ≤ δ₀ ∧ Parallel Q ∧
      (∀ i, ∃ q C, (Q i).Scaled q K J A ρ ξ D h C) ∧
      (∀ i, (Q i).l + 2 ≤ l i ∧ l i ≤ r i ∧ r i ≤ (Q i).r - 3) ∧
      ∀ R : ι → Work,
        (∀ i, (R i).first ∈ Icc (l i - 1 / 4) (l i) ∧ (R i).last ∈ Icc (r i) (r i + 1 / 4)) →
        δ ≤ Real.pi / 8 → (∃ η κ, ∀ i, ∃ C H, (Q i).Ready (R i) ρ η κ C H) →
        (∀ i, (Q i).total (R i) ≠ ∞) → Samples P Q R a ε E u spec

variable {spec : Specification} {a ε b K J A ρ D h M α B Z x δ δ₀ L E : ℝ}

theorem TestBoard.apply (tests : TestBoard spec a ε b K J A ρ D h M α B Z x L δ)
    (pc : 0 < spec.bound) (hb : 10 ≤ b) (pb : 0 < B) (pz : 0 < Z)
    (err : max (multiplier (1 - 5 * b⁻¹) b⁻¹ b⁻¹ - 2) 0 * spec.bound +
      25 * (2 * (diskArea 200).toReal * spec.bound) * (b / b ^ 3) ≤ ε)
    (px : 1 ≤ x) (side : L = x ^ 30) (energy : E = x ^ 18)
    (data : 0 < δ ∧ δ ≤ δ₀ ∧ δ ≤ slopeCutoffAngle ∧
      ∀ {n : ℕ} (P : Packing (Fin n) (x ^ 30) (x ^ 30)),
        P.waste ≤ spec.bound * x ^ 18 →
        ∃ s r : ℝ, s ≤ -10 ∧ x ^ 30 + 10 ≤ r ∧
          ∃ f : Matched P x s r δ M α (b ^ 3) b K J A ρ (b⁻¹ ^ 4) D h b⁻¹ Z, Anchors f B) :
    OnBoard spec a ε b⁻¹ (b⁻¹ ^ 4) K J A ρ D h δ₀ L E := by
  subst L E
  intro n P low
  have p := zero_lt_one.trans_le px
  have pos : 0 < b := by linarith
  have pg : 0 < b⁻¹ := by positivity
  have sg : b⁻¹ ≤ 1 / 10 := by
    rw [← one_div b]
    exact one_div_le_one_div_of_le (by norm_num) hb
  have pe : 0 < x ^ 18 := by positivity
  have hl : 0 ≤ x ^ 30 := by positivity
  have le := (div_le_iff₀ pe).mp low
  obtain ⟨hp,hd,_,data⟩ := data
  obtain ⟨s,r,start,stop,f,anchors⟩ := data P le
  have g := anchors.guaranteed hl px pb (by positivity) pc le (by linarith) (by linarith)
  obtain ⟨dis,scaled,room⟩ := stage_data f (by linarith)
  refine ⟨δ,Index f,inferInstance,windows f,fun i => (windows f i).l + 2,
    fun i => (windows f i).r - 3,hp,hd,dis,scaled,fun i => ⟨le_rfl,room i,le_rfl⟩,?_⟩
  intro R near hs ready fin
  have pad : 1 ≤ 3 * x ^ 2 := by nlinarith
  obtain ⟨η,κ,prepared⟩ := ready
  exact samples f hl hp hs (by positivity) (by positivity) (by positivity) pos.le pad
    (by positivity) pg sg (by linarith) (by linarith) pe low err near prepared
    (tests P le s r start stop f anchors g R near ⟨η,κ,prepared⟩ fin)

end SquarePacking.WastedSpace.SharpWaste.Spans
