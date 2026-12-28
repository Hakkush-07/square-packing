module

public import SquarePacking.WastedSpace.BelowInteger.CappedPaths
public import SquarePacking.WastedSpace.SharpWaste.Spans.FlatSample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Paired trajectories on a side approaching an integer
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.BelowInteger

open Filter SharpWaste SharpWaste.Spans

open Charging Joint

/-- A single selection for both displacements and both flatness tests,
with uniform cutoffs as the offset tends to one. -/
theorem comparison_pairs {M ε σ C V : ℝ}
    (hm : 1 ≤ M) (pe : 0 < ε) (ps : 0 < σ) (pc : 0 < C) (pv : 0 < V) :
    ∃ T η B b₀ : ℝ, 0 < b₀ ∧ 2 ≤ B ∧ 0 < T ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ {m α m' α' : ℝ}, 0 < m → 0 < α → 0 < m' → 0 < α' →
    ∀ {ξ γ Z K D : ℝ}, 0 ≤ ξ → 2 * ξ * (diskArea 200).toReal * M ≤ ε / 8 →
      γ ≤ 1 / 10 → 0 ≤ Z → 0 < K → 0 < D → ∀ᶠ x : ℝ in atTop,
    ∀ {q a : ℝ} {l : ℕ}, 0 < q → q ≤ 1 → B ≤ q * x ^ 9 →
      q = 2 * (1 - a) → q * x ^ 30 = l + a →
    ∀ {n : ℕ} {δ : ℝ} {P : Packing (Fin n) (q * x ^ 30) (q * x ^ 30)},
      1 / x ^ 2 ≤ δ → δ ≤ slopeCutoffAngle → P.waste ≤ M * q * x ^ 18 →
    ∀ {s r N k J A ρ h G H : ℝ}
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
          x y a b T η ε (2 * (σ * q)) p (b₀ / x ^ 6) ∧
        (∫⁻ t, ENNReal.ofReal (windowDensity P.pinwheelCompletion (d.physical (y,t)))) ≤ 1 ∧
        (∀ i, ((f j).large i).clipped (R ⟨j,.inl i⟩) y ≤ 1 / x ^ 7) ∧
        FlatPaths (f j) G y p m α ∧ FlatPaths (f j) G y p m' α' := by
  obtain ⟨T,η,B,b₀,pb,hB,pt,ph,small,get⟩ := capped_pairs hm pe ps pc pv
  refine ⟨T,η,B,b₀,pb,hB,pt,ph,small,?_⟩
  intro m α m' α' pm pa pm' pa' ξ γ Z K D nf fee sg nz pk pd
  have pos := zero_lt_one.trans_le hm
  obtain ⟨A₁,pa₁,flat⟩ := path_flat_on pos pm pa
  obtain ⟨A₂,pa₂,flat'⟩ := path_flat_on pos pm' pa'
  filter_upwards [get nf fee sg nz pk pd,flat,flat',
    eventually_ge_atTop (3 * T ^ 2 * (A₁ + A₂) / σ),eventually_gt_atTop (0 : ℝ)]
    with x pick one two large px
  intro q a l pq sq enough eq side n δ P lo hs waste s r N k J A ρ h G H f R ν
    start stop adj approx ready bill p pp sp j d b
  obtain ⟨price,y,w,cost,S,Y,c,holes,cap⟩ := pick pq sq enough eq side lo hs waste start stop
    adj approx ready (ν := ν) bill pp sp j
  have room : 1 ≤ q * x ^ 9 := by linarith
  obtain ⟨X,cx,good⟩ := one q pq room waste lo hs (f j).flow _ c.inner
  obtain ⟨X',cx',good'⟩ := two q pq room waste lo hs (f j).flow _ c.inner
  have bound : volume (X ∪ X') ≤ ENNReal.ofReal ((A₁ + A₂) * q * x ^ 23) := by
    rw [add_mul,add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (measure_union_le ..).trans (add_le_add cx cx')
  obtain ⟨U,mu,cu,out⟩ := remove_shifts (by positivity) bound p
  have loss : (T / x ^ 12) ^ 2 * (3 * ((A₁ + A₂) * q * x ^ 23)) ≤ σ * q := by
    rw [show (T / x ^ 12) ^ 2 * (3 * ((A₁ + A₂) * q * x ^ 23)) =
      3 * T ^ 2 * (A₁ + A₂) / x * q by field_simp]
    apply mul_le_mul_of_nonneg_right _ pq.le
    exact (div_le_iff₀ px).mpr (by linarith [(div_le_iff₀ ps).mp large])
  refine ⟨price,y,w,cost,S,Y \ U,c.thin (mul_pos ps pq) mu cu loss,holes,cap,?_,?_⟩
  · exact fun _ hz v hv => good v (c.shifted_inside hz.1 hv)
      fun k => out _ hz.2 _ hv (.inl k)
  exact fun _ hz v hv => good' v (c.shifted_inside hz.1 hv)
    fun k => out _ hz.2 _ hv (.inr k)

end SquarePacking.WastedSpace.BelowInteger
