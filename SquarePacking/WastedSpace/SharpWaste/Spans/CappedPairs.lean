module

public import SquarePacking.WastedSpace.SharpWaste.Spans.EndCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The same sample for both peak tests and both phase tests

Exclude the overshoot times of the transverse family. The
comparison line keeps its full travel and energy allowances. Reserve
half the excluded width to control the local waste on the line.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Filter Charging Joint

theorem capped_pairs {a M ε σ C V : ℝ} (ha : 0 < a) (hu : a < 1)
    (hm : 1 ≤ M) (pe : 0 < ε) (ps : 0 < σ) (pc : 0 < C) (pv : 0 < V) :
    ∃ T η b₀ : ℝ, 0 < b₀ ∧ 0 < T ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ {ξ γ Z K D : ℝ}, 0 ≤ ξ → 2 * ξ * (diskArea 200).toReal * M ≤ ε / 8 →
      γ ≤ 1 / 10 → 0 ≤ Z → 0 < K → 0 < D → ∀ᶠ x : ℝ in atTop,
    ∀ {n l : ℕ} {δ : ℝ} {P : Packing (Fin n) (x ^ 30) (x ^ 30)},
      Offset l (x ^ 30) a → 1 / x ^ 2 ≤ δ → δ ≤ slopeCutoffAngle → P.waste ≤ M * x ^ 18 →
    ∀ {s r m α N k J A ρ h G H : ℝ}
      {f : Matched P x s r δ m α N k K J A ρ ξ D h γ Z}
      {R : Index f → Work} {ν : Index f → Measure ℝ}, s ≤ -10 → x ^ 30 + 10 ≤ r →
      (∀ i, Adjusted (windows f i) (R i)) → Approximations f R C G V H →
      (∃ l m, ∀ i, ∃ B H, (windows f i).Ready (R i) ρ l m B H) →
      six (windows f) R (long f) (x ^ 2) (1 / x ^ 7) ν / ENNReal.ofReal (x ^ 18) ≤
        ENNReal.ofReal (2 * M + ε) →
      ∀ {p : ℝ}, 0 < p → p ≤ x ^ 12 → ∀ j,
      let d := across (axis j)
      let b := normalized (x ^ 18) (baseCost (windows f) R (long f) (x ^ 2) (1 / x ^ 7) d)
      b ≤ 2 * M + ε ∧ ∃ y w cost S G,
        ComparisonLine (f j) (traceLine P.pinwheelCompletion δ d y)
          (fun t => magnitude P.pinwheelCompletion δ d (y,t)) w cost S G
          x y a b T η ε σ p (b₀ / x ^ 6) ∧
        (∫⁻ t, ENNReal.ofReal (windowDensity P.pinwheelCompletion (d.physical (y,t)))) ≤ 1 ∧
        ∀ i, ((f j).large i).clipped (R ⟨j,.inl i⟩) y ≤ 1 / x ^ 7 := by
  obtain ⟨T,η,b₀,pb,pt,ph,small,lines⟩ := comparison_lines ha hu hm pe ps pc pv
  refine ⟨T,η,b₀,pb,pt,ph,small,?_⟩
  intro ξ γ Z K D nf fee sg nz pk pd
  have pm := zero_lt_one.trans_le hm
  have q : 0 < fraction M ε / 8 := div_pos (section_fraction pm pe).1 (by norm_num)
  let u := fraction M ε / 8 / 2
  have pu : 0 < u := half_pos q
  filter_upwards [lines nf fee sg nz pk pd,grid_source pk pd,end_scale (T := T) pu pm pc,
    (tendsto_pow_atTop (by decide : 12 ≠ 0)).eventually
      (eventually_ge_atTop ((diskArea 200).toReal * M / u)),
    eventually_gt_atTop (0 : ℝ)] with x pick source bounds large px
  intro n l δ P side lower upper waste s r m α N k J A ρ h G H f R ν
    start stop adj approx ready bill p pp sp j d b
  have hp : 0 < δ := lt_of_lt_of_le (by positivity) lower
  have hs : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at upper; linarith [Real.pi_pos]
  have hl : 0 ≤ x ^ 30 := by positivity
  have src := source hl lower hs (f j)
  obtain ⟨κ,ι,good⟩ := ready
  obtain ⟨X,cx,low⟩ := end_cap hl hp (by positivity : 0 < x ^ 2)
    (by positivity : 0 < 1 / x ^ 7) src (by linarith) (by linarith)
    (R := fun i => R ⟨j,.inl i⟩) (fun i => adj ⟨j,.inl i⟩)
    (fun i => good ⟨j,.inl i⟩) ((approx j).1.trans (ENNReal.ofReal_le_ofReal (bounds.2 _ waste)))
  obtain ⟨cost,sel⟩ := pick side lower upper waste (by linarith) (by linarith)
    adj approx (ν := ν) bill pp sp j
  obtain ⟨iw,mass⟩ := window_density_mass P hl
  have total : (∫ z, windowDensity P.pinwheelCompletion z) ≤ u * x ^ 30 * 1 := by
    rw [mass,mul_one]
    calc
      _ ≤ (diskArea 200).toReal * M * x ^ 18 := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left waste ENNReal.toReal_nonneg
      _ ≤ u * x ^ 12 * x ^ 18 := mul_le_mul_of_nonneg_right
        ((div_le_iff₀' pu).mp large) (by positivity)
      _ = _ := by ring
  obtain ⟨Y,_,cy,goodY⟩ := line_cuts (g := windowDensity P.pinwheelCompletion)
    (continuous_hole_charge _ 200) (fun _ => ENNReal.toReal_nonneg) iw zero_lt_one total d
  have size : volume (X ∪ Y) ≤ ENNReal.ofReal (fraction M ε / 8 * x ^ 30) := by
    refine (measure_union_le ..).trans ((add_le_add cx cy).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold u
    exact le_of_eq (by ring)
  obtain ⟨y,ny,w,v,S,G',c⟩ := sel (X ∪ Y) size
  refine ⟨cost,y,w,v,S,G',c,?_,low y c.inner (fun h => ny (.inl h))
    fun z => (c.line.rate.max_bound z).trans bounds.1⟩
  simpa only [ENNReal.ofReal_one] using (goodY y (fun h => ny (.inr h))).2.2

end SquarePacking.WastedSpace.SharpWaste.Spans
