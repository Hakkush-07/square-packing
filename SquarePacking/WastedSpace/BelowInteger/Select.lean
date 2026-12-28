module

public import SquarePacking.WastedSpace.BelowInteger.LineBounds
public import SquarePacking.WastedSpace.BelowInteger.BaseCost
public import SquarePacking.WastedSpace.SharpWaste.Spans.LineEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Selecting a row or column with a relative error budget
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.BelowInteger

open Filter SharpWaste SharpWaste.Spans

open Charging Joint

theorem select_line {M ε σ C V : ℝ}
    (hm : 1 ≤ M) (pe : 0 < ε) (ps : 0 < σ) (pc : 0 < C) (pv : 0 < V) :
    ∃ T η : ℝ, 0 < T ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ {ξ γ Z : ℝ}, 0 ≤ ξ → 2 * ξ * (diskArea 200).toReal * M ≤ ε / 8 →
      γ ≤ 1 / 10 → 0 ≤ Z → ∀ᶠ x : ℝ in atTop,
    ∀ {q a : ℝ} {l : ℕ}, 0 < q → q ≤ 1 → 1 ≤ q * x ^ 9 →
      q = 2 * (1 - a) → q * x ^ 30 = l + a →
    ∀ {n : ℕ} {δ : ℝ} {P : Packing (Fin n) (q * x ^ 30) (q * x ^ 30)},
      1 / x ^ 2 ≤ δ → δ ≤ Real.pi / 8 → P.waste ≤ M * q * x ^ 18 →
    ∀ {s r m α N k K J A ρ D h G H : ℝ}
      {f : Matched P x s r δ m α N k K J A ρ ξ D h γ (Z * q)}
      {R : Index f → Work} {ν : Index f → Measure ℝ}, s ≤ -4 → q * x ^ 30 + 5 ≤ r →
      (∀ i, Adjusted (windows f i) (R i)) → Approximations f R C G V H →
      six (windows f) R (long f) (x ^ 2) (1 / x ^ 7) ν / ENNReal.ofReal (q * x ^ 18) ≤
        ENNReal.ofReal (2 * M + ε) →
      ∀ d,
      let b := normalized (q * x ^ 18) (baseCost (windows f) R (long f) (x ^ 2) (1 / x ^ 7) d)
      b ≤ 2 * M + ε ∧ ∀ E : Set ℝ, volume E ≤ ENNReal.ofReal (fraction M ε / 4 * (q * x ^ 30)) →
      ∃ y ∈ Icc 0 (q * x ^ 30), y ∉ E ∧ ∃ w : ℝ → ℝ,
        LineData (traceLine P.pinwheelCompletion δ d y)
          (fun t => magnitude P.pinwheelCompletion δ d (y,t)) w x a b T η ε
            (σ * q) (excessTolerance (σ * q) ε T) (q * x ^ 30) := by
  have pm := zero_lt_one.trans_le hm
  have pf := (section_fraction pm pe).1
  have pr : 0 < fraction M ε / 4 := by positivity
  obtain ⟨T,pt,rate⟩ := regular_sections_on pm pr
  obtain ⟨η,pη,sη,moment⟩ := moment_sections hm pr ps
  have tol : 0 < excessTolerance σ ε T := by unfold excessTolerance; positivity
  refine ⟨T,η,pt,pη,sη,?_⟩
  intro ξ γ Z nf fee sg nz
  filter_upwards [relative_price_scale pm pe pc pv tol Z,moment,
    energy_lines pm pr ps,eventually_gt_atTop (0 : ℝ)] with x data low energy px
  intro q a l pq sq enough eq side n δ P lo hs waste s r m α N k K J A ρ D h G H f R ν
    start stop near approx cost d
  have hp := lt_of_lt_of_le (by positivity : 0 < 1 / x ^ 2) lo
  have hl : 0 ≤ q * x ^ 30 := by positivity
  obtain ⟨j,rfl⟩ : ∃ j, axis j = d := by
    cases d
    · exact ⟨true,rfl⟩
    exact ⟨false,rfl⟩
  have le := (ENNReal.div_le_div_right
    (base_le_six (windows f) R (long f) ν (axis j)) _).trans cost
  obtain ⟨fin,bound,price⟩ := finite_charge (by positivity) (by positivity) le
  dsimp only
  rw [price]
  refine ⟨bound,?_⟩
  intro E size
  have w : P.waste ≤ M * (q * x ^ 30) / x ^ 12 := waste.trans_eq (by field_simp)
  obtain ⟨X,bx,go⟩ := rate px hl P w hp hs (axis j)
  obtain ⟨Y,by',small⟩ := low pq enough P waste hp hs (axis j)
  obtain ⟨Z',bz,lower⟩ := energy pq sq enough eq side P waste lo hs (axis j)
  have vol : volume ((E ∪ X) ∪ (Y ∪ Z')) ≤ ENNReal.ofReal (fraction M ε * (q * x ^ 30)) := by
    apply (measure_union_le ..).trans
    apply (add_le_add ((measure_union_le ..).trans (add_le_add size bx))
      ((measure_union_le ..).trans (add_le_add by' bz))).trans_eq
    have nn : 0 ≤ fraction M ε / 4 * (q * x ^ 30) := by positivity
    rw [← ENNReal.ofReal_add nn nn,← ENNReal.ofReal_add (add_nonneg nn nn) (add_nonneg nn nn)]
    congr 1
    ring
  obtain ⟨wide,miss,bill⟩ := data
  obtain ⟨pa,lt,room⟩ := relative_price pm pe px pq ENNReal.toReal_nonneg bound waste nf
    ENNReal.toReal_nonneg fee wide miss (bill pq enough P.waste ⟨P.waste_nonneg hl hl,waste⟩) tol
  have nw := P.waste_nonneg hl hl
  have err := (approx j).2.1
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at err
  obtain ⟨y,board,out,high⟩ := capped_label f R j hl hp hs (by positivity) sg nf start stop
    near pa lt (by positivity) (by positivity) (by positivity) (by positivity) vol fin err room
  obtain ⟨w',bw⟩ := go y (fun e => out (.inl (.inr e)))
  have cg := (field_regular (P.pinwheelCompletion_disjoint hl hl) hp hs).1.norm
  rw [show excessTolerance σ ε T * q = excessTolerance (σ * q) ε T by
    unfold excessTolerance; ring] at high
  exact ⟨y,board,fun e => out (.inl (.inl e)),w',bw,
    cg.comp ((axis j).physical.continuous.comp (continuous_const.prodMk continuous_id')),
    fun t => Complex.abs_re_le_norm (capField P.pinwheelCompletion δ ((axis j).physical (y,t))),
    small y (fun e => out (.inr (.inl e))),
    lower y board (fun e => out (.inr (.inr e))),high⟩

end SquarePacking.WastedSpace.BelowInteger
