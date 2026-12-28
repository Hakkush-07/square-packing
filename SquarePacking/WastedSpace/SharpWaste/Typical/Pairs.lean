module

public import SquarePacking.WastedSpace.SharpWaste.Typical.Samples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Paired paths for any admissible test on each regular line
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Typical

open Spans Charging Filter Spans.Joint

theorem pairs {a M q ε σ C : ℝ} (ha : 0 < a) (hu : a < 1)
    (hm : 1 ≤ M) (pe : 0 < ε) (ps : 0 < σ) (pc : 0 < C) (pq : 0 < q) :
    ∃ T η b₀ : ℝ, 0 < b₀ ∧ 0 < T ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ {m α m' α' : ℝ}, 0 < m → 0 < α → 0 < m' → 0 < α' →
    ∀ {ξ γ Z K D : ℝ}, 0 ≤ Z → 0 < K → 0 < D → ∀ᶠ x : ℝ in atTop,
    ∀ {n l : ℕ} {δ : ℝ} {P : Packing (Fin n) (x ^ 30) (x ^ 30)},
      x ^ 30 = (l : ℝ) + a → 1 / x ^ 2 ≤ δ → δ ≤ slopeCutoffAngle → P.waste ≤ M * x ^ 18 →
    ∀ {s r N k J A ρ h G H V : ℝ}
      {f : Matched P x s r δ m α N k K J A ρ ξ D h γ Z}
      {R : Index f → Work}, s ≤ -10 → x ^ 30 + 10 ≤ r →
      (∀ i, Adjusted (windows f i) (R i)) → Approximations f R C G V H →
      (∃ l m, ∀ i, ∃ B H, (windows f i).Ready (R i) ρ l m B H) →
      ∀ {p : ℝ}, 0 < p → p ≤ x ^ 12 → ∀ j,
      let d := across (axis j)
      let g := magnitude P.pinwheelCompletion δ d
      ∃ X : Set ℝ, volume X ≤ ENNReal.ofReal (5 * q * x ^ 30) ∧
      ∀ y ∈ Icc 0 (x ^ 30), y ∉ X →
        let u := traceLine P.pinwheelCompletion δ d y
        Regular u (fun t => g (y, t)) x a T η σ ∧
        (∀ i, ((f j).large i).clipped (R ⟨j,.inl i⟩) y ≤ 1 / x ^ 7) ∧
        ∀ a' b, Trials u (fun t => g (y, t)) x M T ε σ a' b →
        ∃ w cost S G, ComparisonLine (f j) u (fun t => g (y, t)) w cost S G
          x y a' b T η ε (2 * σ) p (b₀ / x ^ 6) ∧
        FlatPaths (f j) G y p m α ∧ FlatPaths (f j) G y p m' α' := by
  have pos := zero_lt_one.trans_le hm
  obtain ⟨T,η,pt,ph,small,get⟩ := samples ha hu hm pq pe ps
  obtain ⟨b₀,pb,paths⟩ := retain_paths pos pt ps
  refine ⟨T,η,b₀,pb,pt,ph,small,?_⟩
  intro m α m' α' pm pa pm' pa' ξ γ Z K D nz pk pd
  obtain ⟨B,pb,flat⟩ := path_flat pos pm pa
  obtain ⟨B',pb',flat'⟩ := path_flat pos pm' pa'
  filter_upwards [get,flat,flat',paths _ nz,grid_source pk pd,end_scale (T := T) pq pos pc,
    eventually_ge_atTop (3 * T ^ 2 * (B + B') / σ),eventually_ge_atTop (2 : ℝ)]
    with x pick one two follow source bounds large big
  have px : 0 < x := by linarith
  intro n l δ P side lower upper waste s r N k J A ρ h G H V f R
    start stop adj approx ready p pp sp j d g
  have hp : 0 < δ := lt_of_lt_of_le (by positivity) lower
  have hs : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at upper; linarith [Real.pi_pos]
  have hl : 0 ≤ x ^ 30 := by positivity
  have src := source hl lower hs (f j)
  obtain ⟨κ,ι,good⟩ := ready
  obtain ⟨E,ce,low⟩ := end_cap hl hp (by positivity : 0 < x ^ 2)
    (by positivity : 0 < 1 / x ^ 7) src (by linarith) (by linarith)
    (R := fun i => R ⟨j,.inl i⟩) (fun i => adj ⟨j,.inl i⟩)
    (fun i => good ⟨j,.inl i⟩) ((approx j).1.trans (ENNReal.ofReal_le_ofReal (bounds.2 _ waste)))
  obtain ⟨Y,cy,all⟩ := pick side lower upper waste (show |p| ≤ x ^ 12 by rwa [abs_of_pos pp]) d
  refine ⟨E ∪ Y,?_,?_⟩
  · refine (measure_union_le ..).trans ((add_le_add ce cy).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  intro y hy avoid u
  obtain ⟨reg,w,line⟩ := all y hy (fun h => avoid (.inr h))
  refine ⟨reg,low y hy (fun h => avoid (.inl h))
    (fun z => (reg.bounded z).trans bounds.1),?_⟩
  intro a' b trial
  obtain ⟨S,data,inc⟩ := line a' b trial
  have h : y ∈ Icc s r := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  obtain ⟨cost,Y',prepared⟩ := follow lower upper waste (f j) (by linarith) (by linarith)
    h pp sp data
  have c : ComparisonLine (f j) u (fun t => g (y, t)) w cost S Y' x y a' b T η ε σ p
      (b₀ / x ^ 6) :=
    ⟨fixed_buffer big,big,hp,upper,by linarith,by linarith,hy,pp,sp,by positivity,ph,
    (by rw [show x ^ 30 / x ^ 9 = x ^ 21 by field_simp]; exact data),
      rfl,inc,prepared,src⟩
  obtain ⟨X,cx,valid⟩ := one waste lower upper (f j).flow _ c.inner
  obtain ⟨X',cx',valid'⟩ := two waste lower upper (f j).flow _ c.inner
  have bound : volume (X ∪ X') ≤ ENNReal.ofReal ((B + B') * x ^ 23) := by
    rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (measure_union_le ..).trans (add_le_add cx cx')
  obtain ⟨U,mu,cu,out⟩ := remove_shifts (by positivity) bound p
  have loss : (T / x ^ 12) ^ 2 * (3 * ((B + B') * x ^ 23)) ≤ σ := by
    rw [show (T / x ^ 12) ^ 2 * (3 * ((B + B') * x ^ 23)) =
      3 * T ^ 2 * (B + B') / x by field_simp]
    exact (div_le_iff₀ px).mpr (by linarith [(div_le_iff₀ ps).mp large])
  refine ⟨w,cost,S,Y' \ U,c.thin ps mu cu loss,?_,?_⟩
  · exact fun _ hz v hv => valid v (c.shifted_inside hz.1 hv)
      fun k => out _ hz.2 _ hv (.inl k)
  exact fun _ hz v hv => valid' v (c.shifted_inside hz.1 hv)
    fun k => out _ hz.2 _ hv (.inr k)

end SquarePacking.WastedSpace.SharpWaste.Typical
