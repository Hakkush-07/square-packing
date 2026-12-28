module

public import SquarePacking.WastedSpace.Transition.PairCost
public import SquarePacking.WastedSpace.Transition.TrimSpan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two physical span costs in one common family of windows -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste SharpWaste.Spans Filter
open Charging Joint

/-- Once the window geometry and its six costs are supplied, run the
span argument in both directions. The same tolerances work for every
wrapped fraction above β. The bulk price uses the actual fraction. -/
theorem matched_spans {M ε β : ℝ} (hm : 1 ≤ M) (pe : 0 < ε) (pb : 0 < β) (ub : β ≤ 1) :
    ∀ᶠ j : ℕ in atTop,
    let b := (j : ℝ)
    ∀ K D : ℝ, 0 < K → 0 < D → ∀ τ > (0 : ℝ), ∃ α ∈ Ioc (0 : ℝ) τ,
    ∀ U Z : ℝ, 0 ≤ U → 0 < Z → ∀ᶠ x : ℝ in atTop,
    ∀ {k n : ℕ} {a δ : ℝ}, 0 ≤ a → a ≤ 1 / 4 → x ^ 30 = (k : ℝ) + a →
    0 < 1 - a - tolerance (ε / β) / 4 →
    1 / x ^ 2 ≤ δ → δ ≤ 1 / x → δ ≤ slopeCutoffAngle →
    ∀ P : Packing (Fin n) (x ^ 30) (x ^ 30), P.waste ≤ M * x ^ 18 →
    ∀ {s r J A ρ h B : ℝ}, s ≤ -10 → x ^ 30 + 10 ≤ r →
    ∀ f : Matched P x s r δ 10 α (b ^ 3) b K J A ρ (b⁻¹ ^ 4) D h b⁻¹ Z,
    Anchors f B → Guaranteed f U →
    ∀ R : Index f → Work, (∀ i, Adjusted (windows f i) (R i)) →
      (∃ η κ, ∀ i, ∃ C H, (windows f i).Ready (R i) ρ η κ C H) →
      (∀ i, (windows f i).total (R i) ≠ ∞) →
    ∀ ν : Index f → Measure ℝ,
      (∀ i, TimeMeasure
        ((trimmed (windows f) (long f) (1 / x ^ 7)) i |>.value (R i))
        (R i).first (R i).last (ν i)) →
      six (trimmed (windows f) (long f) (1 / x ^ 7)) R (long f) (x ^ 2) (1 / x ^ 7) ν /
          ENNReal.ofReal (x ^ 18) ≤
        ENNReal.ofReal (2 * M + ε) →
      ∀ X : TransportDirection → Set ℝ,
        (∀ d, volume (X d) ≤ ENNReal.ofReal (β * SharpWaste.Spans.fraction M ε / 4 * x ^ 30)) →
      ∀ d, SectionBound (shortSet (windows f) (long f) d) (windows f) R
        ((Z * x ^ 23 + 2 * (3 * x ^ 2)) * (2 * b * (1 / x ^ 6))) →
      β ≤ fraction P d →
        Transition.Spans (fraction P d)
          (normalized (x ^ 18) (baseCost (windows f) R (full f X) (x ^ 2) (1 / x ^ 7) d) +
            2 * (ε / β))
          (normalized (x ^ 18) (peakCost (windows f) R (long f) (x ^ 2) (1 / x ^ 7) d +
            returnCost (trimmed (windows f) (long f) (1 / x ^ 7)) R (long f) ν d) /
            (1 - a - tolerance (ε / β) / 4)) := by
  have pm := zero_lt_one.trans_le hm
  let σ := tolerance (ε / β) / 40
  have ps : 0 < σ := div_pos (tolerance_pos (div_pos pe pb)) (by norm_num)
  have loss : 5 * (2 * σ) ≤ tolerance (ε / β) / 4 := by unfold σ; linarith
  obtain ⟨V,F,V',C,pv,_,pv',pC,approx⟩ := matched_approximations
  obtain ⟨T,η,B,pB,pT,pη,_,pairs⟩ := wrapped_pairs pb hm pe ps pv pv'
  have ep := div_pos pe pb
  have mp := div_pos pm pb
  have lm : M ≤ M / β := (le_div_iff₀ pb).mpr (mul_le_of_le_one_right pm.le ub)
  have le : ε ≤ ε / β := (le_div_iff₀ pb).mpr (mul_le_of_le_one_right pe.le ub)
  obtain ⟨t,pt,st,small,room⟩ := small_shift (M := M / β) ep B
  obtain ⟨m,hm',slabs⟩ := joint_slab pB.le pt st (sq_pos_of_pos pt)
  filter_upwards [stages_ready pe (by positivity : 0 < t / 2) B M] with j stage
  obtain ⟨large,cap,fee,floor,low⟩ := stage
  intro b K D pK pD τ pτ
  have pk : 0 < b := by unfold b; linarith
  have pg : 0 < b⁻¹ := by positivity
  have sg : b⁻¹ ≤ 1 / 10 := by
    rw [← one_div b]
    exact one_div_le_one_div_of_le (by norm_num) large
  have nf : 0 ≤ b⁻¹ ^ 4 := by positivity
  obtain ⟨α,pα,sα,cut,price⟩ := trim_accuracy pt pτ floor F (b ^ 3)
  refine ⟨α,⟨pα,sα⟩,?_⟩
  intro U Z nu pZ
  have mpos : 0 < m := by linarith
  have shape := approx pK pα (by positivity : 0 < b ^ 3) pk.le pD sg nf
  have get := pairs (by norm_num : (0 : ℝ) < 10) pα mpos (by positivity : 0 < t / 3)
    nf low sg pZ.le pK pD
  have limit := scale_limit (η := η) ep pt room T (4 * (2*σ) / η ^ 2) Z b C U V
  filter_upwards [shape,get,limit,slabs,price,small_phase B,eventually_gt_atTop (0 : ℝ)]
    with x app pair err slab slack phase px
  have acc : Accuracy x (ε / β) t B T η (2*σ) Z b C U V (M / β) :=
    ⟨⟨px,ep,pt,pB.le,pT,pη,by positivity,loss,pZ.le,pk.le,pC.le,nu,pv.le,mp.le,small,phase⟩,err⟩
  intro l n a δ ha hu side gap lower upper angle P w s r J A ρ h B' start stop f anchors
    covers R adj work fin ν law budget Xs cutSize d bound pop
  obtain ⟨i,rfl⟩ := axis_exists d
  have estimates := app (by positivity) lower angle anchors R work
  have step : t * x ^ 12 ≤ x ^ 12 := mul_le_of_le_one_left (by positivity) (by linarith)
  obtain ⟨base,y,w',cost,S,G,_,line,_,clip,flat,angles⟩ :=
    pair ha hu side lower angle w start stop adj estimates work budget Xs cutSize
      (by positivity : 0 < t * x ^ 12) step i pop
  let d := across (Joint.axis i)
  have fp := pb.trans_le pop
  have lim := (fraction_bounds P d (by positivity)).1.2
  have bill := budget.trans (ENNReal.ofReal_le_ofReal
    (show 2 * M + ε ≤ 2 * (M / β) + ε / β by linarith only [lm,le]))
  have waste := w.trans (mul_le_mul_of_nonneg_right lm (by positivity : 0 ≤ x ^ 18))
  have hi := (div_le_div_of_nonneg_right base fp.le).trans
    (div_le_div_of_nonneg_left (by positivity) pb pop)
  rw [add_div, mul_div_assoc] at hi
  exact pair_cost (trimmed (windows f) (long f) (1 / x ^ 7)) R (long f) (full f Xs) _ _ _ _
    fp lim ep gap
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top budget)
    line.inner (trimmed_span (f := f) (j := i) line acc slab angles flat lower upper nf
      (fee.trans (by linarith)) waste
      ⟨div_nonneg ENNReal.toReal_nonneg fp.le,hi⟩ cap cut slack pg sg start stop covers adj
      estimates work fin law bound clip bill)

end SquarePacking.WastedSpace.Transition
