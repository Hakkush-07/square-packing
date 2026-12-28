module

public import SquarePacking.WastedSpace.Transition.WrappedPaths
public import SquarePacking.WastedSpace.SharpWaste.Spans.ComparisonPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both comparison shifts on the same wrapped line -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste SharpWaste.Spans Filter
open Charging Joint

/-- Preserve both flatness tests and the end cap after restricting the
choice of a comparison line to a population of relative width at least β. -/
theorem wrapped_pairs {β M ε σ C V : ℝ} (pβ : 0 < β)
    (hm : 1 ≤ M) (pe : 0 < ε) (ps : 0 < σ) (pc : 0 < C) (pv : 0 < V) :
    ∃ T η b₀ : ℝ, 0 < b₀ ∧ 0 < T ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ {m α m' α' : ℝ}, 0 < m → 0 < α → 0 < m' → 0 < α' →
    ∀ {ξ γ Z K D : ℝ}, 0 ≤ ξ → 2 * ξ * (diskArea 200).toReal * M ≤ ε / 8 →
      γ ≤ 1 / 10 → 0 ≤ Z → 0 < K → 0 < D → ∀ᶠ x : ℝ in atTop,
    ∀ {n l : ℕ} {a δ : ℝ} {P : Packing (Fin n) (x ^ 30) (x ^ 30)},
      0 ≤ a → a ≤ 1 / 4 → x ^ 30 = (l : ℝ) + a →
      1 / x ^ 2 ≤ δ → δ ≤ slopeCutoffAngle → P.waste ≤ M * x ^ 18 →
    ∀ {s r N k J A ρ h G H : ℝ}
      {f : Matched P x s r δ m α N k K J A ρ ξ D h γ Z}
      {R : Index f → Work} {ν : Index f → Measure ℝ}, s ≤ -10 → x ^ 30 + 10 ≤ r →
      (∀ i, Adjusted (windows f i) (R i)) → Approximations f R C G V H →
      (∃ l m, ∀ i, ∃ B H, (windows f i).Ready (R i) ρ l m B H) →
      six (trimmed (windows f) (long f) (1 / x ^ 7)) R (long f) (x ^ 2) (1 / x ^ 7) ν /
          ENNReal.ofReal (x ^ 18) ≤
        ENNReal.ofReal (2 * M + ε) →
      ∀ X : TransportDirection → Set ℝ,
        (∀ d, volume (X d) ≤ ENNReal.ofReal (β * Spans.fraction M ε / 4 * x ^ 30)) →
      ∀ {p : ℝ}, 0 < p → p ≤ x ^ 12 → ∀ j,
      let d := across (Joint.axis j)
      β ≤ fraction P d →
      let b := normalized (x ^ 18) (baseCost (windows f) R (full f X) (x ^ 2) (1 / x ^ 7) d)
      b ≤ 2 * M + ε ∧ ∃ y w cost S G,
        1 ≤ lineEnergy d (actualTilt P) y ∧
        ComparisonLine (f j) (traceLine P.pinwheelCompletion δ d y)
          (fun t => magnitude P.pinwheelCompletion δ d (y,t)) w cost S G
          x y a (b / fraction P d) T η (ε / β) (2 * σ) p (b₀ / x ^ 6) ∧
        (∫⁻ t, ENNReal.ofReal (windowDensity P.pinwheelCompletion (d.physical (y,t)))) ≤ 1 ∧
        (∀ i, ((f j).large i).clipped (R ⟨j,.inl i⟩) y ≤ 1 / x ^ 7) ∧
        FlatPaths (f j) G y p m α ∧ FlatPaths (f j) G y p m' α' := by
  obtain ⟨T,η,b₀,pb,pt,ph,small,get⟩ := wrapped_comparison pβ hm pe ps pc pv
  refine ⟨T,η,b₀,pb,pt,ph,small,?_⟩
  intro m α m' α' pm pa pm' pa' ξ γ Z K D nf fee sg nz pk pd
  have pos := zero_lt_one.trans_le hm
  obtain ⟨B,pb,flat⟩ := path_flat pos pm pa
  obtain ⟨B',pb',flat'⟩ := path_flat pos pm' pa'
  have q : 0 < β * Spans.fraction M ε / 8 := by
    have := (section_fraction pos pe).1
    positivity
  let u := β * Spans.fraction M ε / 8 / 2
  have pu : 0 < u := half_pos q
  filter_upwards [get nf fee sg nz pk pd,flat,flat',
    eventually_ge_atTop (3 * T ^ 2 * (B + B') / σ),
    grid_source pk pd,end_scale (T := T) pu pos pc,
    (tendsto_pow_atTop (by decide : 12 ≠ 0)).eventually
      (eventually_ge_atTop ((diskArea 200).toReal * M / u)),
    eventually_gt_atTop (0 : ℝ)] with x pick one two large source bounds tail px
  intro n l a δ P ha hu side lower upper waste s r N k J A ρ h G H f R ν
    start stop adj approx ready bill Xs cutSize p pp sp j d pop b
  have hp : 0 < δ := lt_of_lt_of_le (by positivity) lower
  have hs : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at upper; linarith [Real.pi_pos]
  have hl : 0 ≤ x ^ 30 := by positivity
  have src := source hl lower hs (f j)
  obtain ⟨κ,ι,good⟩ := ready
  obtain ⟨X,cx,low⟩ := end_cap hl hp (by positivity : 0 < x ^ 2)
    (by positivity : 0 < 1 / x ^ 7) src (by linarith) (by linarith)
    (R := fun i => R ⟨j,.inl i⟩) (fun i => adj ⟨j,.inl i⟩)
    (fun i => good ⟨j,.inl i⟩) ((approx j).1.trans (ENNReal.ofReal_le_ofReal (bounds.2 _ waste)))
  obtain ⟨cost,sel⟩ := pick ha hu side lower upper waste (by linarith) (by linarith)
    adj approx (ν := ν) bill Xs cutSize pp sp j pop
  obtain ⟨iw,mass⟩ := window_density_mass P hl
  have total : (∫ z, windowDensity P.pinwheelCompletion z) ≤ u * x ^ 30 * 1 := by
    rw [mass,mul_one]
    calc
      _ ≤ (diskArea 200).toReal * M * x ^ 18 := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left waste ENNReal.toReal_nonneg
      _ ≤ u * x ^ 12 * x ^ 18 := mul_le_mul_of_nonneg_right
        ((div_le_iff₀' pu).mp tail) (by positivity)
      _ = _ := by ring
  obtain ⟨Y,_,cy,goodY⟩ := line_cuts (g := windowDensity P.pinwheelCompletion)
    (continuous_hole_charge _ 200) (fun _ => ENNReal.toReal_nonneg) iw zero_lt_one total d
  have size : volume (X ∪ Y) ≤ ENNReal.ofReal (β * Spans.fraction M ε / 8 * x ^ 30) := by
    refine (measure_union_le ..).trans ((add_le_add cx cy).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold u
    exact le_of_eq (by ring)
  obtain ⟨y,ny,wrap,w,v,S,G',c⟩ := sel (X ∪ Y) size
  have cap : ∀ i, ((f j).large i).clipped (R ⟨j,.inl i⟩) y ≤ 1 / x ^ 7 :=
    low y c.inner (fun h => ny (.inl h)) fun z => (c.line.rate.max_bound z).trans bounds.1
  have holes := (goodY y (fun h => ny (.inr h))).2.2
  rw [ENNReal.ofReal_one] at holes
  obtain ⟨X,cx,good⟩ := one waste lower upper (f j).flow _ c.inner
  obtain ⟨X',cx',good'⟩ := two waste lower upper (f j).flow _ c.inner
  have bound : volume (X ∪ X') ≤ ENNReal.ofReal ((B + B') * x ^ 23) := by
    rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (measure_union_le ..).trans (add_le_add cx cx')
  obtain ⟨U,mu,cu,out⟩ := remove_shifts (by positivity) bound p
  have loss : (T / x ^ 12) ^ 2 * (3 * ((B + B') * x ^ 23)) ≤ σ := by
    rw [show (T / x ^ 12) ^ 2 * (3 * ((B + B') * x ^ 23)) =
      3 * T ^ 2 * (B + B') / x by field_simp]
    exact (div_le_iff₀ px).mpr (by linarith [(div_le_iff₀ ps).mp large])
  refine ⟨cost,y,w,v,S,G' \ U,wrap,c.thin ps mu cu loss,holes,cap,?_,?_⟩
  · exact fun _ hz v hv => good v (c.shifted_inside hz.1 hv)
      fun k => out _ hz.2 _ hv (.inl k)
  exact fun _ hz v hv => good' v (c.shifted_inside hz.1 hv)
    fun k => out _ hz.2 _ hv (.inr k)

end SquarePacking.WastedSpace.Transition
