module

public import SquarePacking.WastedSpace.BelowInteger.ComparisonPairs
public import SquarePacking.WastedSpace.BelowInteger.Contacts
public import SquarePacking.WastedSpace.BelowInteger.TestSpan
public import SquarePacking.WastedSpace.SharpWaste.Spans.TestBoardScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both span tests in both directions at the moving waste scale
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.BelowInteger

open Filter SharpWaste SharpWaste.Spans

open Charging Joint FourAngles

/-- On a board of side q x³⁰ the waste scale is q x¹⁸. The cutoffs
depend only on the requested accuracy, including the threshold on q x⁹. -/
theorem coefficient_le {ε : ℝ} (pe : 0 < ε) :
    ∃ Y : ℝ, 2 ≤ Y ∧ ∀ᶠ x : ℝ in atTop,
    ∀ {q a : ℝ} {l : ℕ}, 0 < q → q ≤ 1 → Y ≤ q * x ^ 9 →
      q = 2 * (1 - a) → q * x ^ 30 = l + a →
    ∀ {n : ℕ} (P : Packing (Fin n) (q * x ^ 30) (q * x ^ 30)),
      coefficientAt (1 / 2) ≤ P.waste / (q * x ^ 18) + 7 / 2 * ε := by
  let M := max 1 (coefficientAt (1 / 2))
  have hm : 1 ≤ M := le_max_left ..
  have pm := zero_lt_one.trans_le hm
  let σ := tolerance ε / 40
  have ps : 0 < σ := div_pos (tolerance_pos pe) (by norm_num)
  have loss : 5 * (2 * σ) ≤ tolerance ε / 4 := by unfold σ; linarith
  obtain ⟨V,F,V',C,pv,_,pv',pC,approx⟩ := matched_approximations
  obtain ⟨T,η,Y,B,pb,hy,pT,pη,_,pairs⟩ := comparison_pairs hm pe ps pv pv'
  obtain ⟨t,pt,st,small,room⟩ := small_shift (M := M) pe B
  obtain ⟨m,hm',slabs⟩ := joint_slab pb.le pt st (sq_pos_of_pos pt)
  obtain ⟨j,stage,windowsReady⟩ := ((stages_ready pe pt B M).and (contact_windows pm pe)).exists
  obtain ⟨large,cap,fee,floor,low⟩ := stage
  let b := (j : ℝ)
  have pk : 0 < b := by unfold b; linarith
  have pg : 0 < b⁻¹ := by positivity
  have sg : b⁻¹ ≤ 1 / 10 := by
    rw [← one_div b]
    exact one_div_le_one_div_of_le (by norm_num) large
  have nf : 0 ≤ b⁻¹ ^ 4 := by positivity
  obtain ⟨K,J,A,ρ,D,h,τ,pK,pD,pτ,supply⟩ := windowsReady
  obtain ⟨α,pα,sα,cut,price⟩ := shift_accuracy pt pτ floor F (b ^ 3)
  obtain ⟨B',Z,pB,pZ,contact⟩ := supply α pα sα
  let U := missingPrice M B' (b ^ 3)
  have nu : 0 ≤ U := by unfold U missingPrice; positivity
  have mpos : 0 < m := by linarith
  have shape := approx pK pα (by positivity : 0 < b ^ 3) pk.le pD sg nf
  have get := pairs (by norm_num : (0 : ℝ) < 10) pα mpos (by positivity : 0 < t / 3)
    nf low sg pZ.le pK pD
  have limit := scale_limit (η := η) pe pt room T (4 * (2 * σ) / η ^ 2) (Z + 6) b C U V
  refine ⟨Y,hy,?_⟩
  filter_upwards [shape,get,limit,slabs,price,small_phase B,contact,eventually_ge_atTop (1 : ℝ)]
    with x app pair err slab slack phase choose hx
  have px := zero_lt_one.trans_le hx
  have acc : Accuracy x ε t B T η (2 * σ) (Z + 6) b C U V M :=
    ⟨⟨px,pe,pt,pb.le,pT,pη,by positivity,loss,by positivity,pk.le,pC.le,nu,pv.le,pm.le,small,
      phase⟩,err⟩
  intro q a l pq sq enough eq side n P
  by_cases cost : P.waste / (q * x ^ 18) ≤ M
  · have positive : 0 < q * x ^ 18 := by positivity
    have w : P.waste ≤ M * q * x ^ 18 := by
      rw [mul_assoc]
      exact (div_le_iff₀ positive).mp cost
    have live : 1 ≤ q * x ^ 9 := by linarith
    obtain ⟨angle,s,r,start,stop,f,R,ν,anchors,covers,adj,work,fin,law,bound,total⟩ :=
      choose pq live P w
    have budget := total.trans (ENNReal.ofReal_le_ofReal
      (show 2 * (P.waste / (q * x ^ 18)) + ε ≤ 2 * M + ε by linarith only [cost]))
    have hl : 0 ≤ q * x ^ 30 := by positivity
    have estimates := app hl le_rfl angle anchors R work
    have step : t * x ^ 12 ≤ x ^ 12 := mul_le_of_le_one_left (by positivity) (by linarith)
    have upper : 1 / x ^ 2 ≤ 1 / x := one_div_le_one_div_of_le px (by nlinarith)
    obtain ⟨_,_,_,_,_,_,v,h',col,row,bill⟩ :=
      finite_board (windows f) R (long f) (x ^ 2) (1 / x ^ 7) ν (r := 1 / 2) pe
        (div_nonneg (P.waste_nonneg hl hl) positive.le) total (by
          intro d
          obtain ⟨i,rfl⟩ := axis_exists d
          obtain ⟨base,y,w',cost',S,G,line,_,clip,flat,angles⟩ :=
            pair pq sq enough eq side le_rfl angle w start stop adj estimates work budget
              (by positivity : 0 < t * x ^ 12) step i
          rw [← mul_assoc 2 σ q] at line
          exact both_of_tests line.inner (test_span (f := f) (j := i) line acc pq hx live eq
            slab angles flat le_rfl upper nf fee w ⟨ENNReal.toReal_nonneg,base⟩ cap cut slack
            pg sg start stop covers adj estimates work fin law (bound _) clip budget))
    exact both_directions (by norm_num) pe v h' col row bill
  have mc : coefficientAt (1 / 2) ≤ M := le_max_right ..
  linarith

end SquarePacking.WastedSpace.BelowInteger
