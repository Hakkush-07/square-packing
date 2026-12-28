module

public import SquarePacking.WastedSpace.BelowInteger.Select
public import SquarePacking.WastedSpace.BelowInteger.Shifts
public import SquarePacking.WastedSpace.SharpWaste.Spans.PhaseLines
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common row or column for energy and the two phase increments
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.BelowInteger

open Filter SharpWaste SharpWaste.Spans

open Charging Joint

/-- Both phase increments, both sign masks and relative energy on the
same set of heights. A further deletion can be chosen after the line. -/
theorem phase_lines {M ε σ C V : ℝ}
    (hm : 1 ≤ M) (pe : 0 < ε) (ps : 0 < σ) (pc : 0 < C) (pv : 0 < V) :
    ∃ T η B : ℝ, 2 ≤ B ∧ 0 < T ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ {ξ γ Z : ℝ}, 0 ≤ ξ → 2 * ξ * (diskArea 200).toReal * M ≤ ε / 8 →
      γ ≤ 1 / 10 → 0 ≤ Z → ∀ᶠ x : ℝ in atTop,
    ∀ {q a : ℝ} {l : ℕ}, 0 < q → q ≤ 1 → B ≤ q * x ^ 9 →
      q = 2 * (1 - a) → q * x ^ 30 = l + a →
    ∀ {n : ℕ} {δ : ℝ} {P : Packing (Fin n) (q * x ^ 30) (q * x ^ 30)},
      1 / x ^ 2 ≤ δ → δ ≤ slopeCutoffAngle → P.waste ≤ M * q * x ^ 18 →
    ∀ {s r m α N k K J A ρ D h G H : ℝ}
      {f : Matched P x s r δ m α N k K J A ρ ξ D h γ (Z * q)}
      {R : Index f → Work} {ν : Index f → Measure ℝ}, s ≤ -4 → q * x ^ 30 + 5 ≤ r →
      (∀ i, Adjusted (windows f i) (R i)) → Approximations f R C G V H →
      six (windows f) R (long f) (x ^ 2) (1 / x ^ 7) ν / ENNReal.ofReal (q * x ^ 18) ≤
        ENNReal.ofReal (2 * M + ε) →
      ∀ {p : ℝ}, |p| ≤ x ^ 12 → ∀ d,
      let b := normalized (q * x ^ 18) (baseCost (windows f) R (long f) (x ^ 2) (1 / x ^ 7) d)
      b ≤ 2 * M + ε ∧ ∀ E : Set ℝ, volume E ≤ ENNReal.ofReal (fraction M ε / 8 * (q * x ^ 30)) →
      ∃ y ∈ Icc 0 (q * x ^ 30), y ∉ E ∧ ∃ w : ℝ → ℝ,
      ∀ U : Set ℝ, MeasurableSet U → volume U ≤ ENNReal.ofReal (q * x ^ 23 / 2) →
      ∃ S : Set ℝ, Disjoint S U ∧
        SampleLine (traceLine P.pinwheelCompletion δ d y)
          (fun t => magnitude P.pinwheelCompletion δ d (y,t)) w S x a b T η ε
            (σ * q) (q * x ^ 30) (q * x ^ 21) ∧
        Increments P.pinwheelCompletion δ d y p x S := by
  obtain ⟨T,η,pt,ph,small,lines⟩ := select_line hm pe ps pc pv
  have pm := zero_lt_one.trans_le hm
  have pf := (section_fraction pm pe).1
  have pr : 0 < fraction M ε / 8 := by positivity
  have pa : 0 < (2 * M + ε) / 2 + ε := by positivity
  obtain ⟨B,pb,shift⟩ := phase_sections hm pa ph small pr
  refine ⟨T,η,max 2 B,le_max_left ..,pt,ph,small,?_⟩
  intro ξ γ Z nf fee sg nz
  filter_upwards [lines nf fee sg nz,shift,line_margins_on pt ph ps,
    eventually_ge_atTop (1 : ℝ)] with x pick shifts margins hx
  have px := zero_lt_one.trans_le hx
  intro q a l pq sq enough eq side n δ P lower upper waste s r m α N k K J A ρ D h G H f R ν
    start stop adj approx bill p step d b
  have large := (le_max_right ..).trans enough
  have big := pb.trans large
  have cap : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at upper; linarith [Real.pi_pos]
  obtain ⟨bound,get⟩ := pick pq sq big eq side lower cap waste start stop adj approx
    (ν := ν) bill d
  obtain ⟨Y,cy,good⟩ := shifts pq sq large P waste lower upper step d
  refine ⟨bound,?_⟩
  intro E size
  have len : volume (E ∪ Y) ≤ ENNReal.ofReal (fraction M ε / 4 * (q * x ^ 30)) := by
    apply (measure_union_le ..).trans
    apply (add_le_add size cy).trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨y,hy,ny,w,line⟩ := get _ len
  obtain ⟨V',mv,cv,ok⟩ := good y hy fun m => ny (.inr m)
  refine ⟨y,hy,fun m => ny (.inl m),w,?_⟩
  intro U mu cu
  have width : volume (U ∪ V') ≤ ENNReal.ofReal (q * x ^ 23) := by
    refine (measure_union_le ..).trans ((add_le_add cu cv).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]
  have room := big.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (by decide : 9 ≤ 23)) pq.le)
  obtain ⟨X,mx,cost,out⟩ := margins pq room line.rate _ (mu.union mv) width
  have masks := line.masks px ph (mul_pos ps pq)
  let S := band (traceLine P.pinwheelCompletion δ d y)
    (fun t => magnitude P.pinwheelCompletion δ d (y,t)) x b ε η X (q * x ^ 30)
  have clean (t) (ht : t ∈ S) := out t ht.1.1 ht.1.2
  refine ⟨S,disjoint_left.mpr (fun t ht h => (clean t ht).2.1 (.inl h)),
    ⟨line.rate,masks,band_measurable line mx,?_,?_,?_,?_,
      band_energy line px pt (mul_pos ps pq) pe mx cost⟩,?_⟩
  · apply le_trans (measure_mono ?_) masks.size
    intro t ht
    exact (half_le_self (by positivity : 0 ≤ η / x ^ 12)).trans ht.2.1
  · exact fun t ht => (clean t ht).1
  · exact fun t ht => ⟨ht.2.1,line.magnitude t,ht.2.2⟩
  · exact fun t ht => (clean t ht).2.2
  intro t ht u hu
  have mid := (clean t ht).1
  have ht' : t ∈ Icc 0 (q * x ^ 30) :=
    ⟨(by positivity : 0 ≤ q * x ^ 21).trans mid.1,mid.2.trans (sub_le_self _ (by positivity))⟩
  apply ok t ht' (fun m => (clean t ht).2.1 (.inr m)) _ u hu
  have bb : b ≤ 2 * M + ε := bound
  exact ⟨ht.2.1.trans (line.magnitude t),ht.2.2.trans
    (div_le_div_of_nonneg_right (by linarith only [bb]) (by positivity))⟩

end SquarePacking.WastedSpace.BelowInteger
