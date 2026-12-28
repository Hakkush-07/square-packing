module

public import SquarePacking.WastedSpace.Transition.FullCost
public import SquarePacking.WastedSpace.Transition.Trim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Capping a section with a prescribed lower bound on the wrapped fraction -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste SharpWaste.Spans Filter
open Charging Joint

theorem capped_wrapped {M ε C V τ ξ γ p : ℝ} (pp : 0 < p)
    (pm : 0 < M) (pe : 0 < ε)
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
      six (trimmed (windows f) (long f) (1 / x ^ 7)) R (long f) (x ^ 2) (1 / x ^ 7) ν /
          ENNReal.ofReal (x ^ 18) ≤
        ENNReal.ofReal (2 * M + ε) →
      ∀ X : TransportDirection → Set ℝ,
        (∀ d, volume (X d) ≤ ENNReal.ofReal (p * Spans.fraction M ε / 4 * x ^ 30)) →
      ∀ d, p ≤ fraction P d →
      let b := normalized (x ^ 18) (baseCost (windows f) R (full f X) (x ^ 2) (1 / x ^ 7) d)
      b ≤ 2 * M + ε ∧ ∀ E : Set ℝ,
        volume E ≤ ENNReal.ofReal (3 * (p * Spans.fraction M ε / 4) * x ^ 30) →
        ∃ y ∈ Icc 0 (x ^ 30), y ∉ E ∧ 1 ≤ lineEnergy d (actualTilt P) y ∧
        excess (magnitude P.pinwheelCompletion δ d)
          ((b / fraction P d / 2 + ε / p / 2) / x ^ 12) (x ^ 30) y ≤
            ENNReal.ofReal (τ * x ^ 12) := by
  filter_upwards [price_scale pm pe (div_pos pc pp) (div_pos pv pp) pt (Z / p),
    eventually_gt_atTop (0 : ℝ),
    (tendsto_pow_atTop (by decide : 5 ≠ 0)).eventually (eventually_gt_atTop ((M + ε) / p))]
    with x data px wide
  intro n δ P hp hs low s r m α N k K J A ρ D h G H f R ν start stop near approx
    cost X cutSize d pop
  obtain ⟨j,rfl⟩ : ∃ j, Joint.axis j = d := by
    cases d
    · exact ⟨true,rfl⟩
    exact ⟨false,rfl⟩
  have le := (ENNReal.div_le_div_right
    ((full_le_base f X R _ (Joint.axis j)).trans
      (base_le_six (trimmed (windows f) (long f) (1 / x ^ 7)) R (long f) ν (Joint.axis j))) _).trans
      cost
  obtain ⟨fin,bound,eq⟩ := finite_charge (by positivity) (by positivity) le
  dsimp only
  rw [eq]
  refine ⟨bound,?_⟩
  intro E size
  have hl : 0 ≤ x ^ 30 := by positivity
  have nw := P.waste_nonneg hl hl
  have pq := (section_fraction pm pe).1
  obtain ⟨_,miss,bill⟩ := data
  have bz : Z * x ^ 23 / p ≤ Spans.fraction M ε * x ^ 30 := by
    rw [show Z * x ^ 23 / p = Z / p * x ^ 23 by ring]; exact miss
  have bv := bill P.waste ⟨nw,low⟩
  rw [show (2 * x ^ 2 + 2) * (C / p) * ((diskArea 200).toReal * P.waste) +
        V / p * P.waste ^ 2 =
      ((2 * x ^ 2 + 2) * C * ((diskArea 200).toReal * P.waste) + V * P.waste ^ 2) / p
      by ring] at bv
  let d := Joint.axis j
  let u := fraction P d
  have pu : 0 < u := pp.trans_le pop
  have uu : u ≤ 1 := (fraction_bounds P d (by positivity)).1.2
  have sw := (div_le_div_of_nonneg_left (show 0 ≤ M + ε by positivity) pp pop).trans_lt wide
  have zz := (div_le_div_of_nonneg_left (show 0 ≤ Z * x ^ 23 by positivity) pp pop).trans bz
  have vv :
      ((2 * x ^ 2 + 2) * C * ((diskArea 200).toReal * P.waste) + V * P.waste ^ 2) / u /
        (τ * x ^ 12) ≤ Spans.fraction M ε * x ^ 30 := by
    apply le_trans _ bv
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) pp pop)
      (by positivity)
  obtain ⟨pa,lt,room⟩ := price_for_fraction pm pe pu uu px ENNReal.toReal_nonneg bound
    low nf ENNReal.toReal_nonneg fee sw rfl zz vv
  have err := (approx j).2.1
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at err
  have q := sub_nonneg.mpr uu
  have missing : volume (lowLines P d) ≤ ENNReal.ofReal ((1-u) * x ^ 30) := by
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top measure_Icc_lt_top.ne
      (measure_mono (show lowLines P d ⊆ Icc 0 (x ^ 30) from fun _ h => h.1)))]
    apply ENNReal.ofReal_le_ofReal
    rw [← measureReal_def, ← (fraction_bounds P d (by positivity)).2, mul_comm (x ^ 30)]
  have union : volume (X d ∪ E) ≤ ENNReal.ofReal (p * Spans.fraction M ε * x ^ 30) := by
    apply (measure_union_le ..).trans
    apply (add_le_add (cutSize d) size).trans_eq
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have both : volume (lowLines P d ∪ (X d ∪ E)) ≤
      ENNReal.ofReal ((1 - u + u * Spans.fraction M ε) * x ^ 30) := by
    apply (measure_union_le ..).trans
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add missing (union.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pop pq.le) (by positivity))))
  obtain ⟨y,hy,out,hi⟩ := capped_full f X R j hl hp hs (by positivity) sg nf start stop near pa lt
    (by positivity) (by positivity) (by positivity) (by positivity) both (by
      exact union_subset_union_right _ subset_union_left) fin err room
  refine ⟨y,hy,fun a => out (.inr (.inr a)),le_of_not_gt (fun a => out (.inl ⟨hy,a⟩)),?_⟩
  apply le_trans _ hi
  apply lintegral_mono
  intro v
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (div_le_div_of_nonneg_right
    (add_le_add le_rfl (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left pe.le pp pop) (by norm_num))) (by positivity)) _)

end SquarePacking.WastedSpace.Transition
