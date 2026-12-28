module

public import SquarePacking.WastedSpace.SharpWaste.Spans.ComparisonPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous tests along almost every row and column
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Typical

open Spans Charging Filter

/-- The cap and target energy are left free until the line has been inspected. -/
structure Regular (u g : ℝ → ℝ) (x r T η σ : ℝ) : Prop where
  bounded : ∀ t, |u t| ≤ T / x ^ 12
  low : smallMoment g (η / x ^ 12) ≤ ENNReal.ofReal σ
  energy : ENNReal.ofReal (2 * (1 - r) - σ) ≤ traceEnergy u

def Trials (u g : ℝ → ℝ) (x M T ε σ : ℝ) (a b : ℝ) :=
  b ∈ Icc 0 (2 * M + ε) ∧ ENNReal.ofReal (2 * (1 - a) - σ) ≤ traceEnergy u ∧
    (∫⁻ t in Icc (-2) (x ^ 30 + 2),
      ENNReal.ofReal (g t - (b / 2 + ε / 2) / x ^ 12)) ≤
        ENNReal.ofReal (excessTolerance σ ε T * x ^ 12)

theorem samples {r M q ε σ : ℝ} (hr : 0 < r) (hu : r < 1)
    (hm : 1 ≤ M) (pq : 0 < q) (pe : 0 < ε) (ps : 0 < σ) :
    ∃ T η : ℝ, 0 < T ∧ 0 < η ∧ η ≤ 1 ∧ ∀ᶠ x : ℝ in atTop,
    ∀ {n l : ℕ} {δ p : ℝ} {P : Packing (Fin n) (x ^ 30) (x ^ 30)},
      x ^ 30 = (l : ℝ) + r → 1 / x ^ 2 ≤ δ → δ ≤ slopeCutoffAngle → P.waste ≤ M * x ^ 18 →
      |p| ≤ x ^ 12 → ∀ d,
      ∃ X : Set ℝ, volume X ≤ ENNReal.ofReal (4 * q * x ^ 30) ∧
      ∀ y ∈ Icc 0 (x ^ 30), y ∉ X →
      let u := traceLine P.pinwheelCompletion δ d y
      let g := fun t => magnitude P.pinwheelCompletion δ d (y, t)
      Regular u g x r T η σ ∧ ∃ w, ∀ a b, Trials u g x M T ε σ a b →
        ∃ S, SampleLine u g w S x a b T η ε σ ∧
          Increments P.pinwheelCompletion δ d y p x S := by
  have pm := zero_lt_one.trans_le hm
  obtain ⟨T,pt,rate⟩ := regular_sections pm pq
  obtain ⟨η,ph,sh,moment⟩ := moment_sections hm pq ps
  refine ⟨T,η,pt,ph,sh,?_⟩
  have pa : 0 < (2 * M + ε) / 2 + ε := by positivity
  filter_upwards [moment,energy_sections hr hu pm pq ps,phase_sections pq hm pa ph sh,
    line_margins pt ph ps,eventually_ge_atTop (1 : ℝ)] with x low energy shifts margins hx
  have px := zero_lt_one.trans_le hx
  intro n l δ p P side lower upper waste step d
  have hp : 0 < δ := lt_of_lt_of_le (by positivity) lower
  have cap : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at upper; linarith [Real.pi_pos]
  obtain ⟨X,bx,go⟩ := rate px P waste hp cap d
  obtain ⟨Y,by',small⟩ := low P waste hp cap d
  obtain ⟨Z,bz,need⟩ := energy (Offset.fixed hr side) P waste lower cap d
  obtain ⟨U,bu,phase⟩ := shifts P waste lower upper step d
  refine ⟨(X ∪ Y) ∪ (Z ∪ U),?_,?_⟩
  · apply (measure_union_le ..).trans
    apply (add_le_add ((measure_union_le ..).trans (add_le_add bx by'))
      ((measure_union_le ..).trans (add_le_add bz bu))).trans_eq
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  intro y hy out u g
  obtain ⟨w,bw⟩ := go y (fun e => out (.inl (.inl e)))
  have low' := small y (fun e => out (.inl (.inr e)))
  refine ⟨⟨bw.max_bound,low',need y hy (fun e => out (.inr (.inl e)))⟩,w,?_⟩
  obtain ⟨V,mv,cv,ok⟩ := phase y hy (fun e => out (.inr (.inr e)))
  have hl : 0 ≤ x ^ 30 := by positivity
  have cg := (field_regular (P.pinwheelCompletion_disjoint hl hl) hp cap).1.norm
  obtain ⟨A,ma,cost,good⟩ := margins bw V mv
    (cv.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hx (by decide))))
  intro a b trial
  have line : LineData u g w x a b T η ε σ (excessTolerance σ ε T) :=
    ⟨bw,cg.comp (d.physical.continuous.comp (continuous_const.prodMk continuous_id')),
      fun t => Complex.abs_re_le_norm (capField P.pinwheelCompletion δ (d.physical (y,t))),
      low',trial.2.1,trial.2.2⟩
  have masks := line.masks px ph ps
  refine ⟨band u g x b ε η A,⟨line.rate,masks,band_measurable line ma,?_,?_,?_,?_,
    band_energy line px pt ps pe ma cost⟩,?_⟩
  · apply le_trans (measure_mono ?_) masks.size
    intro t ht
    exact (half_le_self (by positivity : 0 ≤ η / x ^ 12)).trans ht.2.1
  · exact fun t ht => (good t ht.1.1 ht.1.2).1
  · exact fun t ht => ⟨ht.2.1,line.magnitude t,ht.2.2⟩
  · exact fun t ht => (good t ht.1.1 ht.1.2).2.2
  intro t ht s hs
  obtain ⟨mid,avoid,_⟩ := good t ht.1.1 ht.1.2
  have board : t ∈ Icc 0 (x ^ 30) :=
    ⟨(by positivity : 0 ≤ x ^ 21).trans mid.1,mid.2.trans (sub_le_self _ (by positivity))⟩
  apply ok t board avoid _ s hs
  exact ⟨ht.2.1.trans (line.magnitude t),ht.2.2.trans
    (div_le_div_of_nonneg_right (by linarith only [trial.1.2]) (by positivity))⟩

end SquarePacking.WastedSpace.SharpWaste.Typical
