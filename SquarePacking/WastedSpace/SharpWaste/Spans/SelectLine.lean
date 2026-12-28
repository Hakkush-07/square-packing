module

public import SquarePacking.WastedSpace.SharpWaste.Spans.LineLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choose a row or column with all three integral estimates

The area fraction and energy tolerance determine the rate and small
angle cutoffs. The excess tolerance may then depend on those cutoffs.
A quarter of the available width is reserved for extra exclusions.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Filter Charging Joint

def traceEnergy (f : ℝ → ℝ) := ∫⁻ t, ENNReal.ofReal (f t ^ 2)

structure LineData (f g w : ℝ → ℝ) (x a b T η ε σ τ : ℝ) (L : ℝ := x ^ 30) : Prop where
  rate : RegularLine f w (T / x ^ 12) L
  cont : Continuous g
  magnitude : ∀ t, |f t| ≤ g t
  low : smallMoment g (η / x ^ 12) ≤ ENNReal.ofReal σ
  energy : ENNReal.ofReal (2 * (1 - a) - σ) ≤ traceEnergy f
  high : (∫⁻ t in Icc (-2) (L + 2),
    ENNReal.ofReal (g t - (b / 2 + ε / 2) / x ^ 12)) ≤ ENNReal.ofReal (τ * x ^ 12)

theorem select_line {a M ε σ C V : ℝ} (ha : 0 < a) (hu : a < 1)
    (hm : 1 ≤ M) (pe : 0 < ε) (ps : 0 < σ) (pc : 0 < C) (pv : 0 < V) :
    ∃ T η : ℝ, 0 < T ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ {ξ γ Z : ℝ}, 0 ≤ ξ → 2 * ξ * (diskArea 200).toReal * M ≤ ε / 8 →
      γ ≤ 1 / 10 → 0 ≤ Z → ∀ τ > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
    ∀ {n l : ℕ} {δ : ℝ} {P : Packing (Fin n) (x ^ 30) (x ^ 30)},
      Offset l (x ^ 30) a → 1 / x ^ 2 ≤ δ → δ ≤ Real.pi / 8 → P.waste ≤ M * x ^ 18 →
    ∀ {s r m α N k K J A ρ D h G H : ℝ}
      {f : Matched P x s r δ m α N k K J A ρ ξ D h γ Z}
      {R : Index f → Work} {ν : Index f → Measure ℝ}, s ≤ -4 → x ^ 30 + 5 ≤ r →
      (∀ i, Adjusted (windows f i) (R i)) → Approximations f R C G V H →
      six (windows f) R (long f) (x ^ 2) (1 / x ^ 7) ν / ENNReal.ofReal (x ^ 18) ≤
        ENNReal.ofReal (2 * M + ε) →
      ∀ d,
      let b := normalized (x ^ 18) (baseCost (windows f) R (long f) (x ^ 2) (1 / x ^ 7) d)
      b ≤ 2 * M + ε ∧ ∀ E : Set ℝ, volume E ≤ ENNReal.ofReal (fraction M ε / 4 * x ^ 30) →
      ∃ y ∈ Icc 0 (x ^ 30), y ∉ E ∧ ∃ w : ℝ → ℝ,
        LineData (traceLine P.pinwheelCompletion δ d y)
          (fun t => magnitude P.pinwheelCompletion δ d (y,t)) w x a b T η ε σ τ := by
  have pm := zero_lt_one.trans_le hm
  have pq := (section_fraction pm pe).1
  have q : 0 < fraction M ε / 4 := by positivity
  obtain ⟨T,pt,rate⟩ := regular_sections pm q
  obtain ⟨η,pη,sη,moment⟩ := moment_sections hm q ps
  refine ⟨T,η,pt,pη,sη,?_⟩
  intro ξ γ Z nf fee sg nz τ small
  filter_upwards [capped_sections pm pe pc pv small nf fee sg nz,
    moment,energy_sections ha hu pm q ps,eventually_gt_atTop (0 : ℝ)] with x label low energy px
  intro n l δ P side lo hs waste s r m α N k K J A ρ D h G H f R ν start stop near approx
    cost d
  have hp : 0 < δ := lt_of_lt_of_le (by positivity) lo
  obtain ⟨price,choose⟩ := label hp hs waste start stop near approx cost d
  refine ⟨price,?_⟩
  intro E size
  obtain ⟨X,bx,go⟩ := rate px P waste hp hs d
  obtain ⟨Y,by',small'⟩ := low P waste hp hs d
  obtain ⟨Z,bz,lower⟩ := energy side P waste lo hs d
  have vol : volume ((E ∪ X) ∪ (Y ∪ Z)) ≤ ENNReal.ofReal (fraction M ε * x ^ 30) := by
    apply (measure_union_le ..).trans
    apply (add_le_add ((measure_union_le ..).trans (add_le_add size bx))
      ((measure_union_le ..).trans (add_le_add by' bz))).trans_eq
    have nn : 0 ≤ fraction M ε / 4 * x ^ 30 := by positivity
    rw [← ENNReal.ofReal_add nn nn,← ENNReal.ofReal_add (add_nonneg nn nn) (add_nonneg nn nn)]
    congr 1
    ring
  obtain ⟨y,board,out,high⟩ := choose _ vol
  obtain ⟨w,bw⟩ := go y (fun e => out (.inl (.inr e)))
  have hl : 0 ≤ x ^ 30 := by positivity
  have cg := (field_regular (P.pinwheelCompletion_disjoint hl hl) hp hs).1.norm
  exact ⟨y,board,fun e => out (.inl (.inl e)),w,bw,
    cg.comp (d.physical.continuous.comp (continuous_const.prodMk continuous_id')),
    fun t => Complex.abs_re_le_norm (capField P.pinwheelCompletion δ (d.physical (y,t))),
    small' y (fun e => out (.inr (.inl e))),
    lower y board (fun e => out (.inr (.inr e))),high⟩

end SquarePacking.WastedSpace.SharpWaste.Spans
