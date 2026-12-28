module

public import SquarePacking.WastedSpace.SharpWaste.Spans.FlatSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Paired trajectories with the two flatness scales and the peak cap

The comparison shift and the two transverse tests share one
selection. No parameter for a flatness test affects the uniform
cutoffs controlling energy and the peak.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Filter Charging Joint

theorem comparison_pairs {a M ε σ C V : ℝ} (ha : 0 < a) (hu : a < 1)
    (hm : 1 ≤ M) (pe : 0 < ε) (ps : 0 < σ) (pc : 0 < C) (pv : 0 < V) :
    ∃ T η b₀ : ℝ, 0 < b₀ ∧ 0 < T ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ {m α m' α' : ℝ}, 0 < m → 0 < α → 0 < m' → 0 < α' →
    ∀ {ξ γ Z K D : ℝ}, 0 ≤ ξ → 2 * ξ * (diskArea 200).toReal * M ≤ ε / 8 →
      γ ≤ 1 / 10 → 0 ≤ Z → 0 < K → 0 < D → ∀ᶠ x : ℝ in atTop,
    ∀ {n l : ℕ} {δ : ℝ} {P : Packing (Fin n) (x ^ 30) (x ^ 30)},
      Offset l (x ^ 30) a → 1 / x ^ 2 ≤ δ → δ ≤ slopeCutoffAngle → P.waste ≤ M * x ^ 18 →
    ∀ {s r N k J A ρ h G H : ℝ}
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
          x y a b T η ε (2 * σ) p (b₀ / x ^ 6) ∧
        (∫⁻ t, ENNReal.ofReal (windowDensity P.pinwheelCompletion (d.physical (y,t)))) ≤ 1 ∧
        (∀ i, ((f j).large i).clipped (R ⟨j,.inl i⟩) y ≤ 1 / x ^ 7) ∧
        FlatPaths (f j) G y p m α ∧ FlatPaths (f j) G y p m' α' := by
  obtain ⟨T,η,b₀,pb,pt,ph,small,get⟩ := capped_pairs ha hu hm pe ps pc pv
  refine ⟨T,η,b₀,pb,pt,ph,small,?_⟩
  intro m α m' α' pm pa pm' pa' ξ γ Z K D nf fee sg nz pk pd
  have pos := zero_lt_one.trans_le hm
  obtain ⟨B,pb,flat⟩ := path_flat pos pm pa
  obtain ⟨B',pb',flat'⟩ := path_flat pos pm' pa'
  filter_upwards [get nf fee sg nz pk pd,flat,flat',
    eventually_ge_atTop (3 * T ^ 2 * (B + B') / σ),eventually_gt_atTop (0 : ℝ)]
    with x pick one two large px
  intro n l δ P side lo hs waste s r N k J A ρ h G H f R ν
    start stop adj approx ready bill p pp sp j d b
  obtain ⟨price,y,w,cost,S,Y,c,holes,cap⟩ := pick side lo hs waste start stop adj approx ready
    (ν := ν) bill pp sp j
  obtain ⟨X,cx,good⟩ := one waste lo hs (f j).flow _ c.inner
  obtain ⟨X',cx',good'⟩ := two waste lo hs (f j).flow _ c.inner
  have bound : volume (X ∪ X') ≤ ENNReal.ofReal ((B + B') * x ^ 23) := by
    rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (measure_union_le ..).trans (add_le_add cx cx')
  obtain ⟨U,mu,cu,out⟩ := remove_shifts (by positivity) bound p
  have loss : (T / x ^ 12) ^ 2 * (3 * ((B + B') * x ^ 23)) ≤ σ := by
    rw [show (T / x ^ 12) ^ 2 * (3 * ((B + B') * x ^ 23)) =
      3 * T ^ 2 * (B + B') / x by field_simp]
    exact (div_le_iff₀ px).mpr (by linarith [(div_le_iff₀ ps).mp large])
  refine ⟨price,y,w,cost,S,Y \ U,c.thin ps mu cu loss,holes,cap,?_,?_⟩
  · exact fun _ hz v hv => good v (c.shifted_inside hz.1 hv)
      fun k => out _ hz.2 _ hv (.inl k)
  exact fun _ hz v hv => good' v (c.shifted_inside hz.1 hv)
    fun k => out _ hz.2 _ hv (.inr k)

end SquarePacking.WastedSpace.SharpWaste.Spans
