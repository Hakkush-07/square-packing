module

public import SquarePacking.WastedSpace.Transition.SelectWrapped
public import SquarePacking.WastedSpace.SharpWaste.Spans.ComparisonLines
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparison paths on an actual wrapped section -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste SharpWaste.Spans Filter
open Charging Joint

/-- Select a single wrapped line for both shifts, together with the
path estimates on its surviving sample. Here β is a lower bound on
the wrapped fraction and p is the transverse displacement. -/
theorem wrapped_comparison {β M ε σ C V : ℝ} (pb : 0 < β)
    (hm : 1 ≤ M) (pe : 0 < ε) (ps : 0 < σ) (pc : 0 < C) (pv : 0 < V) :
    ∃ T η b₀ : ℝ, 0 < b₀ ∧ 0 < T ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ {ξ γ Z K D : ℝ}, 0 ≤ ξ → 2 * ξ * (diskArea 200).toReal * M ≤ ε / 8 →
      γ ≤ 1 / 10 → 0 ≤ Z → 0 < K → 0 < D → ∀ᶠ x : ℝ in atTop,
    ∀ {n l : ℕ} {a δ : ℝ} {P : Packing (Fin n) (x ^ 30) (x ^ 30)},
      0 ≤ a → a ≤ 1 / 4 → x ^ 30 = (l : ℝ) + a →
      1 / x ^ 2 ≤ δ → δ ≤ slopeCutoffAngle → P.waste ≤ M * x ^ 18 →
    ∀ {s r m α N k J A ρ h G H : ℝ}
      {f : Matched P x s r δ m α N k K J A ρ ξ D h γ Z}
      {R : Index f → Work} {ν : Index f → Measure ℝ}, s ≤ -5 → x ^ 30 + 5 ≤ r →
      (∀ i, Adjusted (windows f i) (R i)) → Approximations f R C G V H →
      six (trimmed (windows f) (long f) (1 / x ^ 7)) R (long f) (x ^ 2) (1 / x ^ 7) ν /
          ENNReal.ofReal (x ^ 18) ≤
        ENNReal.ofReal (2 * M + ε) →
      ∀ X : TransportDirection → Set ℝ,
        (∀ d, volume (X d) ≤ ENNReal.ofReal (β * Spans.fraction M ε / 4 * x ^ 30)) →
      ∀ {p : ℝ}, 0 < p → p ≤ x ^ 12 → ∀ j,
      let d := across (Joint.axis j)
      β ≤ fraction P d →
      let b := normalized (x ^ 18) (baseCost (windows f) R (full f X) (x ^ 2) (1 / x ^ 7) d)
      b ≤ 2 * M + ε ∧ ∀ E : Set ℝ, volume E ≤ ENNReal.ofReal (β * Spans.fraction M ε / 8 * x ^ 30) →
      ∃ y ∉ E, 1 ≤ lineEnergy d (actualTilt P) y ∧ ∃ w cost S G,
        ComparisonLine (f j) (traceLine P.pinwheelCompletion δ d y)
          (fun t => magnitude P.pinwheelCompletion δ d (y,t)) w cost S G
          x y a (b / fraction P d) T η (ε / β) σ p (b₀ / x ^ 6) := by
  obtain ⟨T,η,pt,ph,small,lines⟩ := select_wrapped pb hm pe ps pc pv
  obtain ⟨b₀,po,get⟩ := retain_paths (zero_lt_one.trans_le hm) pt ps
  refine ⟨T,η,b₀,po,pt,ph,small,?_⟩
  intro ξ γ Z K D nf fee sg nz pk pd
  have pm := zero_lt_one.trans_le hm
  have pq := (section_fraction pm pe).1
  have q : 0 < β * Spans.fraction M ε / 8 := by positivity
  have pa : 0 < (2 * M + ε) / β / 2 + ε / β := by positivity
  have tol : 0 < excessTolerance σ (ε / β) T := by unfold excessTolerance; positivity
  filter_upwards [lines nf fee sg nz _ tol, phase_sections q hm pa ph small,
    line_margins pt ph ps, get _ nz, grid_source pk pd,eventually_ge_atTop (2 : ℝ)]
    with x pick shifts margins paths source big
  intro n l a δ P ha hu side lower upper waste s r m α N k J A ρ h G H f R ν
    start stop adj approx bill Xs cutSize p pp sp j d pop b
  have px : 0 < x := by linarith
  have hp : 0 < δ := lt_of_lt_of_le (by positivity) lower
  have hs : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at upper; linarith [Real.pi_pos]
  have hl : 0 ≤ x ^ 30 := by positivity
  have step : |p| ≤ x ^ 12 := by rwa [abs_of_pos pp]
  obtain ⟨cap,line⟩ := pick ha hu side lower hs waste (by linarith) stop adj approx
    (ν := ν) bill Xs cutSize d pop
  refine ⟨cap,?_⟩
  intro E size
  obtain ⟨Y,cy,good⟩ := shifts P waste lower upper step d
  have len : volume (E ∪ Y) ≤ ENNReal.ofReal (β * Spans.fraction M ε / 4 * x ^ 30) := by
    apply (measure_union_le ..).trans
    apply (add_le_add size cy).trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨y,hy,ny,wrap,w,data⟩ := line _ len
  obtain ⟨U,mu,cu,ok⟩ := good y hy fun h => ny (.inr h)
  have sz := cu.trans (ENNReal.ofReal_le_ofReal
    (pow_le_pow_right₀ (by linarith : 1 ≤ x) (by decide : 21 ≤ 23)))
  obtain ⟨X,mx,charge,out⟩ := margins data.rate U mu sz
  let u := traceLine P.pinwheelCompletion δ d y
  let g := fun t => magnitude P.pinwheelCompletion δ d (y,t)
  have sample : ∃ S : Set ℝ, Disjoint S U ∧
      SampleLine u g w S x a (b / fraction P d) T η (ε / β) σ := by
    have masks := data.masks px ph ps
    refine ⟨band _ _ _ _ _ _ X,?_,data.rate,masks,band_measurable data mx,?_,?_,?_,?_,
      band_energy data px pt ps (div_pos pe pb) mx charge⟩
    · exact disjoint_left.mpr fun t ht => (out t ht.1.1 ht.1.2).2.1
    · apply le_trans (measure_mono ?_) masks.size
      intro t ht
      exact (half_le_self (by positivity : 0 ≤ η / x ^ 12)).trans ht.2.1
    · exact fun t ht => (out t ht.1.1 ht.1.2).1
    · exact fun t ht => ⟨ht.2.1,data.magnitude t,ht.2.2⟩
    · exact fun t ht => (out t ht.1.1 ht.1.2).2.2
  obtain ⟨S,away,valid⟩ := sample
  have inside : y ∈ Icc s r := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  obtain ⟨cost,G',prepared⟩ := paths lower upper waste (f j) (by linarith) (by linarith)
    inside pp sp valid
  refine ⟨y,fun a => ny (.inl a),wrap,w,cost,S,G',fixed_buffer big,big,hp,upper,
    start,stop,hy,pp,sp,by positivity,ph,
    (by rw [show x ^ 30 / x ^ 9 = x ^ 21 by field_simp]; exact valid),
    rfl,?_,prepared,source hl lower hs (f j)⟩
  intro t ht z hz
  have mid := valid.inside ht
  have ht' : t ∈ Icc 0 (x ^ 30) :=
    ⟨(by positivity : 0 ≤ x ^ 21).trans mid.1,mid.2.trans (sub_le_self _ (by positivity))⟩
  apply ok t ht' (fun h => disjoint_left.mp away ht h) _ z hz
  obtain ⟨lo,le,hi⟩ := valid.angles t ht
  have price : b ≤ 2 * M + ε := cap
  have eff : b / fraction P d ≤ (2 * M + ε) / β :=
    (div_le_div_of_nonneg_right price (pb.trans_le pop).le).trans
      (div_le_div_of_nonneg_left (by positivity) pb pop)
  exact ⟨lo.trans le,hi.trans (div_le_div_of_nonneg_right
    (add_le_add (div_le_div_of_nonneg_right eff (by norm_num)) le_rfl) (by positivity))⟩

end SquarePacking.WastedSpace.Transition
