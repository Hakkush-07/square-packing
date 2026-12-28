module

public import SquarePacking.WastedSpace.SharpWaste.Spans.PairRise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparison pairs on the two matched families

The line tolerances and the coefficient of the path cutoff depend
only on the waste bound and the desired accuracy. In particular
they precede the restart parameters and the choice of the shift.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Filter Charging Joint

theorem comparison_lines {a M ε σ C V : ℝ} (ha : 0 < a) (hu : a < 1)
    (hm : 1 ≤ M) (pe : 0 < ε) (ps : 0 < σ) (pc : 0 < C) (pv : 0 < V) :
    ∃ T η b₀ : ℝ, 0 < b₀ ∧ 0 < T ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ {ξ γ Z K D : ℝ}, 0 ≤ ξ → 2 * ξ * (diskArea 200).toReal * M ≤ ε / 8 →
      γ ≤ 1 / 10 → 0 ≤ Z → 0 < K → 0 < D → ∀ᶠ x : ℝ in atTop,
    ∀ {n l : ℕ} {δ : ℝ} {P : Packing (Fin n) (x ^ 30) (x ^ 30)},
      Offset l (x ^ 30) a → 1 / x ^ 2 ≤ δ → δ ≤ slopeCutoffAngle → P.waste ≤ M * x ^ 18 →
    ∀ {s r m α N k J A ρ h G H : ℝ}
      {f : Matched P x s r δ m α N k K J A ρ ξ D h γ Z}
      {R : Index f → Work} {ν : Index f → Measure ℝ}, s ≤ -5 → x ^ 30 + 5 ≤ r →
      (∀ i, Adjusted (windows f i) (R i)) → Approximations f R C G V H →
      six (windows f) R (long f) (x ^ 2) (1 / x ^ 7) ν / ENNReal.ofReal (x ^ 18) ≤
        ENNReal.ofReal (2 * M + ε) →
      ∀ {p : ℝ}, 0 < p → p ≤ x ^ 12 → ∀ j,
      let d := across (axis j)
      let b := normalized (x ^ 18) (baseCost (windows f) R (long f) (x ^ 2) (1 / x ^ 7) d)
      b ≤ 2 * M + ε ∧ ∀ E : Set ℝ, volume E ≤ ENNReal.ofReal (fraction M ε / 8 * x ^ 30) →
      ∃ y ∉ E, ∃ w cost S G,
        ComparisonLine (f j) (traceLine P.pinwheelCompletion δ d y)
          (fun t => magnitude P.pinwheelCompletion δ d (y,t)) w cost S G
          x y a b T η ε σ p (b₀ / x ^ 6) := by
  obtain ⟨T,η,pt,ph,small,lines⟩ := phase_lines ha hu hm pe ps pc pv
  obtain ⟨b₀,pb,get⟩ := retain_paths (zero_lt_one.trans_le hm) pt ps
  refine ⟨T,η,b₀,pb,pt,ph,small,?_⟩
  intro ξ γ Z K D nf fee sg nz pk pd
  filter_upwards [lines nf fee sg nz,get _ nz,grid_source pk pd,eventually_ge_atTop (2 : ℝ)]
    with x pick paths source big
  intro n l δ P side lower upper waste s r m α N k J A ρ h G H f R ν
    start stop adj approx bill p pp sp j d b
  have px : 0 < x := by linarith
  have hp : 0 < δ := lt_of_lt_of_le (by positivity) lower
  have hs : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at upper; linarith [Real.pi_pos]
  have hl : 0 ≤ x ^ 30 := by positivity
  have step : |p| ≤ x ^ 12 := by rwa [abs_of_pos pp]
  obtain ⟨cap,line⟩ := pick side lower upper waste (by linarith) stop adj approx
    (ν := ν) bill step d
  refine ⟨cap,?_⟩
  intro E size
  obtain ⟨y,hy,out,w,ok⟩ := line E size
  obtain ⟨S,_,data,inc⟩ := ok ∅ MeasurableSet.empty (by rw [measure_empty]; exact zero_le)
  have h : y ∈ Icc s r := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  obtain ⟨cost,G',prepared⟩ := paths lower upper waste (f j) (by linarith) (by linarith)
    h pp sp data
  exact ⟨y,out,w,cost,S,G',fixed_buffer big,big,hp,upper,start,stop,hy,pp,sp,by positivity,ph,
    (by rw [show x ^ 30 / x ^ 9 = x ^ 21 by field_simp]; exact data),
    rfl,inc,prepared,source hl lower hs (f j)⟩

end SquarePacking.WastedSpace.SharpWaste.Spans
