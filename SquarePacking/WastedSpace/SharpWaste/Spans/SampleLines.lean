module

public import SquarePacking.WastedSpace.SharpWaste.Spans.LineMargins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The energy, amplitude and sign tests on one line in either direction

The upper amplitude is the normalized base charge divided by two,
plus slack. At the raw angle scale the energy unit is exactly one.
The width and height exceptions are chosen in that order.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Filter Charging Joint

structure SampleLine (f g w : ℝ → ℝ) (S : Set ℝ) (x a b T η ε σ : ℝ)
    (L : ℝ := x ^ 30) (J : ℝ := x ^ 21) : Prop where
  rate : RegularLine f w (T / x ^ 12) (L)
  masks : SignMasks f w (η / x ^ 12) (4 * σ / η ^ 2 * x ^ 24) (4 * T / η)
  measurable : MeasurableSet S
  size : volume S ≤ ENNReal.ofReal (4 * σ / η ^ 2 * x ^ 24)
  inside : S ⊆ Icc (J) (L - J)
  angles : ∀ t ∈ S, η / x ^ 12 ≤ |f t| ∧ |f t| ≤ g t ∧ g t ≤ (b / 2 + ε) / x ^ 12
  stable : ∀ t ∈ S, ∀ z, |z - t| ≤ J → |f z - f t| ≤ η / x ^ 12 / 4
  energy : ENNReal.ofReal (2 * (1 - a) - 4 * σ) ≤ ∫⁻ t in S, ENNReal.ofReal (f t ^ 2)

theorem sample_lines {a M ε σ C V : ℝ} (ha : 0 < a) (hu : a < 1)
    (hm : 1 ≤ M) (pe : 0 < ε) (ps : 0 < σ) (pc : 0 < C) (pv : 0 < V) :
    ∃ T η : ℝ, 0 < T ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ {ξ γ Z : ℝ}, 0 ≤ ξ → 2 * ξ * (diskArea 200).toReal * M ≤ ε / 8 →
      γ ≤ 1 / 10 → 0 ≤ Z → ∀ᶠ x : ℝ in atTop,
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
      ∀ U : Set ℝ, MeasurableSet U → volume U ≤ ENNReal.ofReal (x ^ 23) →
      ∃ S : Set ℝ, Disjoint S U ∧
        SampleLine (traceLine P.pinwheelCompletion δ d y)
          (fun t => magnitude P.pinwheelCompletion δ d (y,t)) w S x a b T η ε σ := by
  obtain ⟨T,η,pt,ph,small,lines⟩ := select_line ha hu hm pe ps pc pv
  refine ⟨T,η,pt,ph,small,?_⟩
  intro ξ γ Z nf fee sg nz
  have tol : 0 < excessTolerance σ ε T := by unfold excessTolerance; positivity
  filter_upwards [lines nf fee sg nz _ tol,line_margins pt ph ps,eventually_gt_atTop (0 : ℝ)]
    with x pick margins px
  intro n l δ P side lower upper waste s r m α N k K J A ρ D h G H f R ν
    start stop adj approx bill d b
  obtain ⟨bound,get⟩ := pick side lower upper waste start stop adj approx (ν := ν) bill d
  refine ⟨bound,?_⟩
  intro E size
  obtain ⟨y,hy,ny,w,line⟩ := get E size
  refine ⟨y,hy,ny,w,?_⟩
  intro U mu cu
  obtain ⟨X,mx,cost,out⟩ := margins line.rate U mu cu
  have masks := line.masks px ph ps
  refine ⟨band _ _ _ _ _ _ X,?_,line.rate,masks,band_measurable line mx,?_,?_,?_,?_,
    band_energy line px pt ps pe mx cost⟩
  · exact disjoint_left.mpr fun t ht => (out t ht.1.1 ht.1.2).2.1
  · apply le_trans (measure_mono ?_) masks.size
    intro t ht
    exact (half_le_self (by positivity : 0 ≤ η / x ^ 12)).trans ht.2.1
  · exact fun t ht => (out t ht.1.1 ht.1.2).1
  · exact fun t ht => ⟨ht.2.1,line.magnitude t,ht.2.2⟩
  · exact fun t ht => (out t ht.1.1 ht.1.2).2.2

end SquarePacking.WastedSpace.SharpWaste.Spans
