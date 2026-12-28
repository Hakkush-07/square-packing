module

public import SquarePacking.WastedSpace.SharpWaste.Spans.PriceRoom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Straight sections on a positive fraction of the board

Every exceptional set of at most the stated fraction of the side
misses a label whose excess is small. This applies separately to each
axis using the same adjusted windows and the same time measures.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging Joint Filter

theorem base_le_six {ι α : Type} [Fintype α] {tile : ι → UnitSquare} {δ W μ : ℝ}
    (Q : α → Tube tile δ) (R : α → Work) (long : α → Bool) (ν : α → Measure ℝ)
    (d : TransportDirection) :
    baseCost Q R long W μ d ≤ six Q R long W μ ν := by
  unfold six baseCost
  cases d
  · exact le_add_right (le_add_right (le_add_right le_rfl))
  exact le_add_right (le_add_right (le_add_left le_rfl))

theorem finite_charge {E B : ℝ} {v : ℝ≥0∞} (pe : 0 < E) (nb : 0 ≤ B)
    (h : v / ENNReal.ofReal E ≤ ENNReal.ofReal B) :
    v ≠ ∞ ∧ v.toReal / E ≤ B ∧ normalized E v = v.toReal / E := by
  have ne := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have a := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_div,ENNReal.toReal_ofReal pe.le,ENNReal.toReal_ofReal nb] at a
  refine ⟨?_,a,by rw [normalized,ENNReal.toReal_div,ENNReal.toReal_ofReal pe.le]⟩
  intro eq
  rw [eq,ENNReal.top_div,ite_eq_right ENNReal.ofReal_ne_top] at ne
  exact ne rfl

theorem capped_sections {M ε C V τ ξ γ : ℝ} (pm : 0 < M) (pe : 0 < ε)
    (pc : 0 < C) (pv : 0 < V) (pt : 0 < τ)
    (nf : 0 ≤ ξ) (fee : 2 * ξ * (diskArea 200).toReal * M ≤ ε / 8)
    (sg : γ ≤ 1 / 10) {Z : ℝ} (nz : 0 ≤ Z) :
    ∀ᶠ x : ℝ in atTop,
    ∀ {n : ℕ} {δ : ℝ} {P : Packing (Fin n) (x ^ 30) (x ^ 30)},
      0 < δ → δ ≤ Real.pi / 8 → P.waste ≤ M * x ^ 18 →
    ∀ {s r m α N k K J A ρ D h G H : ℝ}
      {f : Matched P x s r δ m α N k K J A ρ ξ D h γ Z}
      {R : Index f → Work} {ν : Index f → Measure ℝ}, s ≤ -4 → x ^ 30 + 5 ≤ r →
      (∀ i, Adjusted (windows f i) (R i)) → Approximations f R C G V H →
      six (windows f) R (long f) (x ^ 2) (1 / x ^ 7) ν / ENNReal.ofReal (x ^ 18) ≤
        ENNReal.ofReal (2 * M + ε) →
      ∀ d,
      let b := normalized (x ^ 18) (baseCost (windows f) R (long f) (x ^ 2) (1 / x ^ 7) d)
      b ≤ 2 * M + ε ∧ ∀ E : Set ℝ, volume E ≤ ENNReal.ofReal (fraction M ε * x ^ 30) →
        ∃ y ∈ Icc 0 (x ^ 30), y ∉ E ∧ excess (magnitude P.pinwheelCompletion δ d)
          ((b / 2 + ε / 2) / x ^ 12) (x ^ 30) y ≤ ENNReal.ofReal (τ * x ^ 12) := by
  filter_upwards [price_scale pm pe pc pv pt Z,eventually_gt_atTop (0 : ℝ)]
    with x data px
  intro n δ P hp hs low s r m α N k K J A ρ D h G H f R ν start stop near approx cost d
  obtain ⟨j,rfl⟩ : ∃ j, axis j = d := by
    cases d
    · exact ⟨true,rfl⟩
    exact ⟨false,rfl⟩
  have le := (ENNReal.div_le_div_right
    (base_le_six (windows f) R (long f) ν (axis j)) _).trans cost
  obtain ⟨fin,bound,eq⟩ := finite_charge (by positivity) (by positivity) le
  dsimp only
  rw [eq]
  refine ⟨bound,?_⟩
  intro E size
  have hl : 0 ≤ x ^ 30 := by positivity
  have nw := P.waste_nonneg hl hl
  have pq := (section_fraction pm pe).1
  obtain ⟨wide,miss,bill⟩ := data
  obtain ⟨pa,lt,room⟩ := price_room pm pe px ENNReal.toReal_nonneg bound low nf
    ENNReal.toReal_nonneg fee wide rfl miss (bill P.waste ⟨nw,low⟩)
  have err := (approx j).2.1
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at err
  exact capped_label f R j hl hp hs (by positivity) sg nf start stop near pa lt
    (by positivity) (by positivity) (by positivity) (by positivity) size fin err room

end SquarePacking.WastedSpace.SharpWaste.Spans
