module

public import SquarePacking.WastedSpace.Transition.CappedWrapped
public import SquarePacking.WastedSpace.Transition.WrappedEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A wrapped line with the energy, moment, variation and cap estimates -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste SharpWaste.Spans Filter
open Charging Joint

/-- With at least a proportion p wrapped, the price per selected
line uses the actual wrapped fraction. Both the lower threshold on
the population and the tolerances precede the choice of a board. -/
theorem select_wrapped {p M ε σ C V : ℝ} (pp : 0 < p)
    (hm : 1 ≤ M) (pe : 0 < ε) (ps : 0 < σ) (pc : 0 < C) (pv : 0 < V) :
    ∃ T η : ℝ, 0 < T ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ {ξ γ Z : ℝ}, 0 ≤ ξ → 2 * ξ * (diskArea 200).toReal * M ≤ ε / 8 →
      γ ≤ 1 / 10 → 0 ≤ Z → ∀ τ > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
    ∀ {n l : ℕ} {a δ : ℝ} {P : Packing (Fin n) (x ^ 30) (x ^ 30)},
      0 ≤ a → a ≤ 1 / 4 → x ^ 30 = (l : ℝ) + a →
      1 / x ^ 2 ≤ δ → δ ≤ Real.pi / 8 → P.waste ≤ M * x ^ 18 →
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
      b ≤ 2 * M + ε ∧ ∀ E : Set ℝ, volume E ≤ ENNReal.ofReal (p * Spans.fraction M ε / 4 * x ^ 30) →
      ∃ y ∈ Icc 0 (x ^ 30), y ∉ E ∧ 1 ≤ lineEnergy d (actualTilt P) y ∧ ∃ w : ℝ → ℝ,
        LineData (traceLine P.pinwheelCompletion δ d y)
          (fun t => magnitude P.pinwheelCompletion δ d (y,t)) w x a (b / fraction P d) T η
            (ε / p) σ τ := by
  have pm := zero_lt_one.trans_le hm
  have pq := (section_fraction pm pe).1
  have q : 0 < p * Spans.fraction M ε / 6 := by positivity
  obtain ⟨T,pt,rate⟩ := regular_sections pm q
  obtain ⟨η,pη,sη,moment⟩ := moment_sections hm q ps
  refine ⟨T,η,pt,pη,sη,?_⟩
  intro ξ γ Z nf fee sg nz τ small
  filter_upwards [capped_wrapped pp pm pe pc pv small nf fee sg nz,
    moment,wrapped_sections pm q ps,eventually_gt_atTop (0 : ℝ)] with x label low energy px
  intro n l a δ P ha hu side lo hs waste s r m α N k K J A ρ D h G H f R ν start stop near approx
    cost cut cutSize d pop
  have hp : 0 < δ := lt_of_lt_of_le (by positivity) lo
  obtain ⟨price,choose⟩ := label hp hs waste start stop near approx cost cut cutSize d pop
  refine ⟨price,?_⟩
  intro E size
  obtain ⟨X,bx,go⟩ := rate px P waste hp hs d
  obtain ⟨Y,by',small'⟩ := low P waste hp hs d
  obtain ⟨Z,bz,lower⟩ := energy ha hu side P waste lo hs d
  have vol : volume ((E ∪ X) ∪ (Y ∪ Z)) ≤
      ENNReal.ofReal (3 * (p * Spans.fraction M ε / 4) * x ^ 30) := by
    apply (measure_union_le ..).trans
    apply (add_le_add ((measure_union_le ..).trans (add_le_add size bx))
      ((measure_union_le ..).trans (add_le_add by' bz))).trans_eq
    have nn : 0 ≤ p * Spans.fraction M ε / 4 * x ^ 30 := by positivity
    have nq : 0 ≤ p * Spans.fraction M ε / 6 * x ^ 30 := by positivity
    rw [← ENNReal.ofReal_add nn nq, ← ENNReal.ofReal_add nq nq,
      ← ENNReal.ofReal_add (add_nonneg nn nq) (add_nonneg nq nq)]
    congr 1
    ring
  obtain ⟨y,board,out,wrap,high⟩ := choose _ vol
  obtain ⟨w,bw⟩ := go y (fun e => out (.inl (.inr e)))
  have hl : 0 ≤ x ^ 30 := by positivity
  have cg := (field_regular (P.pinwheelCompletion_disjoint hl hl) hp hs).1.norm
  exact ⟨y,board,fun e => out (.inl (.inl e)),wrap,w,bw,
    cg.comp (d.physical.continuous.comp (continuous_const.prodMk continuous_id')),
    fun t => Complex.abs_re_le_norm (capField P.pinwheelCompletion δ (d.physical (y,t))),
    small' y (fun e => out (.inr (.inl e))),
    lower y board wrap (fun e => out (.inr (.inr e))),high⟩

end SquarePacking.WastedSpace.Transition
