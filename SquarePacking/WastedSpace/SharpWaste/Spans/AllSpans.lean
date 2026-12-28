module

public import SquarePacking.WastedSpace.SharpWaste.Spans.TestBoardScale
public import SquarePacking.WastedSpace.SharpWaste.Spans.Matching
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both spans in both directions, with one set of parameters

First fix the energy loss, then the path cap and the shift. The
stage is chosen before the accuracy of the short profiles and
the final lower bound on the size of the board.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Filter Charging Joint FourAngles

theorem matched_tests_on {a : ℝ} (ha : 0 < a) (hu : a < 1) {boards : ℕ → ℝ}
    (grow : Tendsto boards atTop atTop) (near : ∀ᶠ j in atTop, ∃ k, Offset k (boards j) a) :
    MatchedTests a (usual a) boards := by
  intro ε pe
  have pc : 0 < coefficientAt a := mul_pos (by norm_num) (optimizer_pos hu)
  let M := max 1 (coefficientAt a)
  have hm : 1 ≤ M := le_max_left ..
  have pm := zero_lt_one.trans_le hm
  let σ := tolerance ε / 40
  have ps : 0 < σ := div_pos (tolerance_pos pe) (by norm_num)
  have loss : 5 * (2 * σ) ≤ tolerance ε / 4 := by unfold σ; linarith
  obtain ⟨V,F,V',C,pv,_,pv',pC,approx⟩ := matched_approximations
  obtain ⟨T,η,B,pb,pT,pη,_,pairs⟩ := comparison_pairs ha hu hm pe ps pv pv'
  obtain ⟨t,pt,st,small,room⟩ := small_shift (M := M) pe B
  obtain ⟨m,hm',slabs⟩ := joint_slab pb.le pt st (sq_pos_of_pos pt)
  filter_upwards [stages_ready pe pt B M] with j stage
  obtain ⟨large,cap,fee,floor,low⟩ := stage
  let b := (j : ℝ)
  have pk : 0 < b := by unfold b; linarith
  have pg : 0 < b⁻¹ := by positivity
  have sg : b⁻¹ ≤ 1 / 10 := by
    rw [← one_div b]
    exact one_div_le_one_div_of_le (by norm_num) large
  have nf : 0 ≤ b⁻¹ ^ 4 := by positivity
  intro K J A ρ D h pK _ _ _ pD _ τ pτ
  obtain ⟨α,pα,sα,cut,price⟩ := shift_accuracy pt pτ floor F (b ^ 3)
  refine ⟨10,α,le_rfl,pα,sα,?_⟩
  intro B' Z pB pZ
  let U := missingPrice (coefficientAt a) B' (b ^ 3)
  have nu : 0 ≤ U := by unfold U missingPrice; positivity
  have mpos : 0 < m := by linarith
  have shape := approx pK pα (by positivity : 0 < b ^ 3) pk.le pD sg nf
  have get := pairs (by norm_num : (0 : ℝ) < 10) pα mpos (by positivity : 0 < t / 3)
    nf low sg pZ.le pK pD
  have limit := scale_limit (η := η) pe pt room T (4 * (2*σ) / η ^ 2) Z b C U V
  apply test_board_on (valid := fun k L => Offset k L a) grow near
  filter_upwards [shape,get,limit,slabs,price,small_phase B,eventually_gt_atTop (0 : ℝ)]
    with x app pair err slab slack phase px
  have acc : Accuracy x ε t B T η (2*σ) Z b C U V M :=
    ⟨⟨px,pe,pt,pb.le,pT,pη,by positivity,loss,pZ.le,pk.le,pC.le,nu,pv.le,pm.le,small,phase⟩,err⟩
  intro l δ side lower upper angle n P waste s r start stop f anchors covers R adj work fin
    ν law total d bound
  obtain ⟨i,rfl⟩ := axis_exists d
  have w : P.waste ≤ M * x ^ 18 :=
    waste.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  have budget : six (windows f) R (long f) (x ^ 2) (1 / x ^ 7) ν / ENNReal.ofReal (x ^ 18) ≤
      ENNReal.ofReal (2 * M + ε) := by
    have cost := (div_le_iff₀ (by positivity : 0 < x ^ 18)).mpr w
    exact total.trans (ENNReal.ofReal_le_ofReal (by linarith only [cost]))
  have estimates := app (by positivity) lower angle anchors R work
  have step : t * x ^ 12 ≤ x ^ 12 := mul_le_of_le_one_left (by positivity) (by linarith)
  obtain ⟨base,y,w',cost,S,G,line,_,clip,flat,angles⟩ :=
    pair side lower angle w start stop adj estimates work budget
      (by positivity : 0 < t * x ^ 12) step i
  exact both_of_tests line.inner (test_span (f := f) (j := i)
    line acc slab angles flat lower upper nf fee w ⟨ENNReal.toReal_nonneg,base⟩ cap cut slack
    pg sg start stop covers adj estimates work fin law bound clip budget)

theorem matched_tests {a : ℝ} (ha : 0 < a) (hu : a < 1) : MatchedTests a :=
  matched_tests_on ha hu (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right ha.le)
    tendsto_natCast_atTop_atTop) (Eventually.of_forall fun k => ⟨k,Offset.fixed ha rfl⟩)

/-- For offsets between a/2 and a the normalized cost is bounded
below by the coefficient at a, with arbitrarily small fixed slack. -/
theorem interval_lower {a u : ℝ} (ha : 0 < a) (hu : a < 1) {boards : ℕ → ℝ}
    (grow : Tendsto boards atTop atTop) (near : ∀ᶠ j in atTop, ∃ k, Offset k (boards j) a)
    (lt : u < coefficientAt a) :
    ∀ᶠ j in atTop, u < minimumWaste (boards j) / boards j ^ (3 / 5 : ℝ) := by
  have pc : 0 < coefficientAt a := mul_pos (by norm_num) (optimizer_pos hu)
  have supply := (matched_tests_on ha hu grow near).supply_on grow pc
  exact ((supply.families_on grow).tests_on grow).lower hu lt

end SquarePacking.WastedSpace.SharpWaste.Spans
