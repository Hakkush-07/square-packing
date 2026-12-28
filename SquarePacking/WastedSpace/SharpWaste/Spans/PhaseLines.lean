module

public import SquarePacking.WastedSpace.SharpWaste.Spans.RatioLimits
public import SquarePacking.WastedSpace.SharpWaste.Spans.SignShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sampling a row and a column with the two phase increments

The phase shifts may depend on the board. The energy, both signs
and both displacement estimates hold on a common set. There is
still room to remove bad lines and bad heights independently.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Filter Charging Joint

def Increments {ι : Type} (tile : ι → UnitSquare) (δ : ℝ) (d : TransportDirection)
    (y p x : ℝ) (S : Set ℝ) :=
  ∀ t ∈ S, ∀ s ∈ ({p, -p} : Set ℝ), crossError tile δ d y t s ≤ 1 / x ^ 2

theorem phase_lines {a M ε σ C V : ℝ} (ha : 0 < a) (hu : a < 1)
    (hm : 1 ≤ M) (pe : 0 < ε) (ps : 0 < σ) (pc : 0 < C) (pv : 0 < V) :
    ∃ T η : ℝ, 0 < T ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ {ξ γ Z : ℝ}, 0 ≤ ξ → 2 * ξ * (diskArea 200).toReal * M ≤ ε / 8 →
      γ ≤ 1 / 10 → 0 ≤ Z → ∀ᶠ x : ℝ in atTop,
    ∀ {n l : ℕ} {δ : ℝ} {P : Packing (Fin n) (x ^ 30) (x ^ 30)},
      Offset l (x ^ 30) a → 1 / x ^ 2 ≤ δ → δ ≤ slopeCutoffAngle → P.waste ≤ M * x ^ 18 →
    ∀ {s r m α N k K J A ρ D h G H : ℝ}
      {f : Matched P x s r δ m α N k K J A ρ ξ D h γ Z}
      {R : Index f → Work} {ν : Index f → Measure ℝ}, s ≤ -4 → x ^ 30 + 5 ≤ r →
      (∀ i, Adjusted (windows f i) (R i)) → Approximations f R C G V H →
      six (windows f) R (long f) (x ^ 2) (1 / x ^ 7) ν / ENNReal.ofReal (x ^ 18) ≤
        ENNReal.ofReal (2 * M + ε) →
      ∀ {p : ℝ}, |p| ≤ x ^ 12 → ∀ d,
      let b := normalized (x ^ 18) (baseCost (windows f) R (long f) (x ^ 2) (1 / x ^ 7) d)
      b ≤ 2 * M + ε ∧ ∀ E : Set ℝ, volume E ≤ ENNReal.ofReal (fraction M ε / 8 * x ^ 30) →
      ∃ y ∈ Icc 0 (x ^ 30), y ∉ E ∧ ∃ w : ℝ → ℝ,
      ∀ U : Set ℝ, MeasurableSet U → volume U ≤ ENNReal.ofReal (x ^ 23 / 2) →
      ∃ S : Set ℝ, Disjoint S U ∧
        SampleLine (traceLine P.pinwheelCompletion δ d y)
          (fun t => magnitude P.pinwheelCompletion δ d (y,t)) w S x a b T η ε σ ∧
        Increments P.pinwheelCompletion δ d y p x S := by
  obtain ⟨T,η,pt,ph,small,lines⟩ := sample_lines ha hu hm pe ps pc pv
  refine ⟨T,η,pt,ph,small,?_⟩
  intro ξ γ Z nf fee sg nz
  have pm := zero_lt_one.trans_le hm
  have pq := (section_fraction pm pe).1
  have q : 0 < fraction M ε / 8 := by positivity
  have pa : 0 < (2 * M + ε) / 2 + ε := by positivity
  filter_upwards [lines nf fee sg nz,phase_sections q hm pa ph small,
    eventually_ge_atTop (2 : ℝ)]
    with x pick shifts big
  have px : 0 < x := by linarith
  intro n l δ P side lower upper waste s r m α N k K J A ρ D h G H f R ν
    start stop adj approx bill p step d b
  have cap : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at upper; linarith [Real.pi_pos]
  obtain ⟨bound,get⟩ := pick side lower cap waste start stop adj approx (ν := ν) bill d
  obtain ⟨Y,cy,good⟩ := shifts P waste lower upper step d
  refine ⟨bound,?_⟩
  intro E size
  have len : volume (E ∪ Y) ≤ ENNReal.ofReal (fraction M ε / 4 * x ^ 30) := by
    apply (measure_union_le ..).trans
    apply (add_le_add size cy).trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨y,hy,ny,w,line⟩ := get _ len
  obtain ⟨V',mv,cv,ok⟩ := good y hy fun m => ny (.inr m)
  refine ⟨y,hy,fun m => ny (.inl m),w,?_⟩
  intro U mu cu
  have width : volume (U ∪ V') ≤ ENNReal.ofReal (x ^ 23) := by
    refine (measure_union_le ..).trans ((add_le_add cu cv).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have g : 2 ≤ x ^ 2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ x ^ 21)]
  obtain ⟨S,out,data⟩ := line _ (mu.union mv) width
  refine ⟨S,out.mono_right subset_union_left,data,?_⟩
  intro t ht s hs
  have mid := data.inside ht
  have ht' : t ∈ Icc 0 (x ^ 30) :=
    ⟨(by positivity : 0 ≤ x ^ 21).trans mid.1,mid.2.trans (sub_le_self _ (by positivity))⟩
  apply ok t ht' (fun m => disjoint_left.mp out ht (.inr m)) _ s hs
  obtain ⟨lo,le,hi⟩ := data.angles t ht
  have bb : b ≤ 2 * M + ε := bound
  exact ⟨lo.trans le,hi.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩

end SquarePacking.WastedSpace.SharpWaste.Spans
