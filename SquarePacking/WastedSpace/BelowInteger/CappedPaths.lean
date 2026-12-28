module

public import SquarePacking.WastedSpace.BelowInteger.PhaseLines
public import SquarePacking.WastedSpace.SharpWaste.Spans.EndCap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Relative path selection with bounded end costs
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.BelowInteger

open Filter SharpWaste SharpWaste.Spans

open Charging Joint

/-- Choose the comparison line away from excess end costs and large local
waste. The exceptional width shrinks in proportion to the side. -/
theorem capped_pairs {M ε σ C V : ℝ}
    (hm : 1 ≤ M) (pe : 0 < ε) (ps : 0 < σ) (pc : 0 < C) (pv : 0 < V) :
    ∃ T η B b₀ : ℝ, 0 < b₀ ∧ 2 ≤ B ∧ 0 < T ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ {ξ γ Z K D : ℝ}, 0 ≤ ξ → 2 * ξ * (diskArea 200).toReal * M ≤ ε / 8 →
      γ ≤ 1 / 10 → 0 ≤ Z → 0 < K → 0 < D → ∀ᶠ x : ℝ in atTop,
    ∀ {q a : ℝ} {l : ℕ}, 0 < q → q ≤ 1 → B ≤ q * x ^ 9 →
      q = 2 * (1 - a) → q * x ^ 30 = l + a →
    ∀ {n : ℕ} {δ : ℝ} {P : Packing (Fin n) (q * x ^ 30) (q * x ^ 30)},
      1 / x ^ 2 ≤ δ → δ ≤ slopeCutoffAngle → P.waste ≤ M * q * x ^ 18 →
    ∀ {s r m α N k J A ρ h G H : ℝ}
      {f : Matched P x s r δ m α N k K J A ρ ξ D h γ (Z * q)}
      {R : Index f → Work} {ν : Index f → Measure ℝ}, s ≤ -10 → q * x ^ 30 + 10 ≤ r →
      (∀ i, Adjusted (windows f i) (R i)) → Approximations f R C G V H →
      (∃ l m, ∀ i, ∃ B H, (windows f i).Ready (R i) ρ l m B H) →
      six (windows f) R (long f) (x ^ 2) (1 / x ^ 7) ν / ENNReal.ofReal (q * x ^ 18) ≤
        ENNReal.ofReal (2 * M + ε) →
      ∀ {p : ℝ}, 0 < p → p ≤ x ^ 12 → ∀ j,
      let d := across (axis j)
      let b := normalized (q * x ^ 18) (baseCost (windows f) R (long f) (x ^ 2) (1 / x ^ 7) d)
      b ≤ 2 * M + ε ∧ ∃ y w cost S G,
        ComparisonLine (f j) (traceLine P.pinwheelCompletion δ d y)
          (fun t => magnitude P.pinwheelCompletion δ d (y,t)) w cost S G
          x y a b T η ε (σ * q) p (b₀ / x ^ 6) ∧
        (∫⁻ t, ENNReal.ofReal (windowDensity P.pinwheelCompletion (d.physical (y,t)))) ≤ 1 ∧
        (∀ i, ((f j).large i).clipped (R ⟨j,.inl i⟩) y ≤ 1 / x ^ 7) := by
  obtain ⟨T,η,B,hB,pt,ph,small,lines⟩ := phase_lines hm pe ps pc pv
  have pm := zero_lt_one.trans_le hm
  obtain ⟨b₀,pb,keep⟩ := retain_scaled pm pt ps
  refine ⟨T,η,B,b₀,pb,hB,pt,ph,small,?_⟩
  intro ξ γ Z K D nf fee sg nz pk pd
  let u := fraction M ε / 8 / 2
  have pu : 0 < u := half_pos (div_pos (section_fraction pm pe).1 (by norm_num))
  filter_upwards [lines nf fee sg nz,keep Z nz,grid_source pk pd,end_scale (T := T) pu pm pc,
    (tendsto_pow_atTop (by decide : 12 ≠ 0)).eventually
      (eventually_ge_atTop ((diskArea 200).toReal * M / u)),eventually_ge_atTop (2 : ℝ)]
    with x pick paths source bounds large big
  intro q a l pq sq enough eq side n δ P lower upper waste s r m α N k J A ρ h G H f R ν
    start stop adj approx ready bill p pp sp j d b
  have px : 0 < x := by linarith
  have hp : 0 < δ := lt_of_lt_of_le (by positivity) lower
  have hs : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at upper; linarith [Real.pi_pos]
  have hl : 0 ≤ q * x ^ 30 := by positivity
  have src := source hl lower hs (f j)
  obtain ⟨κ,ι,good⟩ := ready
  have err : (2 * x ^ 2 + 2) * C * ((diskArea 200).toReal * P.waste) ≤
      x ^ 2 * (1 / x ^ 7 / 2) * (u * (q * x ^ 30)) := by
    have t := bounds.2 (P.waste / q) ((div_le_iff₀ pq).mpr (by linarith only [waste]))
    have e := mul_le_mul_of_nonneg_right t pq.le
    rw [mul_assoc ((2 * x ^ 2 + 2) * C) _ q,mul_assoc (diskArea 200).toReal _ q,
      div_mul_cancel₀ _ pq.ne'] at e
    linarith only [e]
  obtain ⟨X,cx,low⟩ := end_cap hl hp (by positivity : 0 < x ^ 2)
    (by positivity : 0 < 1 / x ^ 7) src (by linarith) (by linarith)
    (R := fun i => R ⟨j,.inl i⟩) (fun i => adj ⟨j,.inl i⟩)
    (fun i => good ⟨j,.inl i⟩) ((approx j).1.trans (ENNReal.ofReal_le_ofReal err))
  obtain ⟨iw,mass⟩ := window_density_mass P hl
  have total : (∫ z, windowDensity P.pinwheelCompletion z) ≤ u * (q * x ^ 30) * 1 := by
    rw [mass,mul_one]
    linarith only [mul_le_mul_of_nonneg_left waste
      (show 0 ≤ (diskArea 200).toReal from ENNReal.toReal_nonneg),
      mul_le_mul_of_nonneg_right ((div_le_iff₀ pu).mp large) (by positivity : 0 ≤ q * x ^ 18)]
  obtain ⟨Y,_,cy,goodY⟩ := line_cuts (g := windowDensity P.pinwheelCompletion)
    (continuous_hole_charge _ 200) (fun _ => ENNReal.toReal_nonneg) iw zero_lt_one total d
  have size : volume (X ∪ Y) ≤ ENNReal.ofReal (fraction M ε / 8 * (q * x ^ 30)) := by
    refine (measure_union_le ..).trans ((add_le_add cx cy).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold u
    exact le_of_eq (by ring)
  have step : |p| ≤ x ^ 12 := by rwa [abs_of_pos pp]
  obtain ⟨cap,line⟩ := pick pq sq enough eq side lower upper waste (by linarith) (by linarith)
    adj approx (ν := ν) bill step d
  obtain ⟨y,hy,out,w,ok⟩ := line _ size
  obtain ⟨S,_,data,inc⟩ := ok ∅ MeasurableSet.empty (by rw [measure_empty]; exact zero_le)
  have inside : y ∈ Icc s r := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  obtain ⟨cost,G',prepared⟩ := paths q pq (by linarith) lower upper waste (f j) (by linarith)
    (by linarith) inside pp sp data
  have radius : q * x ^ 30 / x ^ 9 = q * x ^ 21 := by field_simp
  have buffer : 2 * x ^ 12 ≤ q * x ^ 30 / x ^ 9 := by
    rw [radius]
    linarith only [mul_le_mul_of_nonneg_right (hB.trans enough) (by positivity : 0 ≤ x ^ 12)]
  refine ⟨cap,y,w,cost,S,G',⟨buffer,big,hp,upper,by linarith,by linarith,hy,pp,sp,
    by positivity,ph,
    by rw [radius]; exact data,rfl,inc,prepared,src⟩,?_,
    low y hy (fun h => out (.inl h)) fun z => (data.rate.max_bound z).trans bounds.1⟩
  simpa only [ENNReal.ofReal_one] using (goodY y (fun h => out (.inr h))).2.2

end SquarePacking.WastedSpace.BelowInteger
