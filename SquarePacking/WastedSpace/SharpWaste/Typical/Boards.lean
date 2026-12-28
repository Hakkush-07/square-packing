module

public import SquarePacking.WastedSpace.SharpWaste.Typical.Pairs
public import SquarePacking.WastedSpace.SharpWaste.Typical.Windows
public import SquarePacking.WastedSpace.SharpWaste.ThreeAngles.Angles
public import SquarePacking.WastedSpace.SharpWaste.ThreeAngles.Directions
public import SquarePacking.WastedSpace.SharpWaste.Spans.AllSpans
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous tests and variation budgets on typical lines
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Typical

open Spans Charging Filter ThreeAngles Spans.Joint

/-- All lines are tested against the same two complementary charges.
The parameters of each trial may depend on the line. -/
def Survey {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (δ : ℝ)
    (j : TransportDirection) (x r M ε d B U N : ℝ) (bill : (ℝ → ℝ) → Prop) :=
  1 / x ^ 2 ≤ δ ∧ δ ≤ 1 / x ∧ δ ≤ slopeCutoffAngle ∧
  ∃ T η σ κ : ℝ, 0 < T ∧ 0 < η ∧ 0 < σ ∧ σ ≤ ε ∧
    0 < κ ∧ κ ≤ ε ∧ κ ≤ excessTolerance σ ε T ∧
  ∃ c : ℝ → ℝ, bill c ∧ Measurable c ∧ (∀ y, 0 ≤ c y) ∧
    (∫⁻ y, ENNReal.ofReal (c y)) ≤ ENNReal.ofReal ((B / 2 + ε / 4) * x ^ 30) ∧
  ∃ X : Set ℝ, volume X ≤ ENNReal.ofReal (3 * fraction M ε * x ^ 30) ∧
    ∀ y ∈ Icc 0 (x ^ 30), y ∉ X →
      let u := traceLine P.pinwheelCompletion δ j y
      let g := fun t => magnitude P.pinwheelCompletion δ j (y, t)
      Regular u g x r T η σ ∧ (∀ a b, Trials u g x M T ε σ a b → Direction a ε d b U N) ∧
        ∃ p b h, WindowAt g p x (c y) b h κ

def tests (M lo hi H : ℝ) : Specification where
  bound := M
  test := by
    intro n L δ P ι i Q R long W μ ν j r ε E
    let B := normalized E (baseCost Q R long W μ j)
    let U := normalized E (peakCost Q R long W μ j)
    let N := normalized E (returnCost Q R long ν j)
    exact ∀ d ∈ Icc lo hi, HighAt P H d →
      Direction r ε d B U N ∧ Survey P δ j (rootScale L) r M ε d B U N
        (Pays Q R long μ j (rootScale L))

theorem board_tests {a M lo hi H : ℝ} (ha : 0 < a) (hu : a < 1)
    (hm : 1 ≤ M) (pl : 0 < lo) : MatchedTests a (tests M lo hi H) := by
  intro ε pe
  have pm := zero_lt_one.trans_le hm
  let σ := min (tolerance ε / 40) ε
  have ps : 0 < σ := lt_min (div_pos (tolerance_pos pe) (by norm_num)) pe
  have loss : 5 * (2 * σ) ≤ tolerance ε / 4 := by
    linarith only [show σ ≤ tolerance ε / 40 from min_le_left ..]
  have pq := (section_fraction pm pe).1
  obtain ⟨V,F,V',C,pv,_,pv',pC,approx⟩ := matched_approximations
  obtain ⟨T,η,B,pb,pT,pη,_,sample⟩ := pairs ha hu hm pe ps pv
    (show 0 < fraction M ε / 5 by positivity)
  have ptol : 0 < excessTolerance σ ε T := by unfold excessTolerance; positivity
  let κ := min ε (excessTolerance σ ε T)
  have pkp : 0 < κ := lt_min pe ptol
  obtain ⟨t,pt,lt,st,small,room⟩ := choose_shift (M := M) (h := hi) pl pe B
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
  let U := missingPrice M B' (b ^ 3)
  have nu : 0 ≤ U := by unfold U missingPrice; positivity
  have mpos : 0 < m := by linarith
  have shape := approx pK pα (by positivity : 0 < b ^ 3) pk.le pD sg nf
  have get := sample (by norm_num : (0 : ℝ) < 10) pα mpos (by positivity : 0 < t / 3)
    (ξ := b⁻¹ ^ 4) (γ := b⁻¹) pZ.le pK pD
  have pr := rawFactor_pos
  have limit := choose_scale (η := η) pl pt room T (4 * (2 * σ) / η ^ 2) Z b C U
    (V + 2 * rawFactor)
  apply test_board_scale ha
  filter_upwards [shape,get,limit,slabs,price,small_phase B,eventually_ge_atTop 1,
    eventually_ge_atTop hi,eventually_ge_atTop (H / t),
    windows_on_lines (Z := Z) pm pe pv pv' pkp nf low sg,
    capped_sections pm pe pv pv' ptol nf low sg pZ.le]
      with x app pair err slab slack phase hx top size onLines capped
  have px := zero_lt_one.trans_le hx
  have acc : Parameters x ε t B T η (2 * σ) Z b C U (V + 2 * rawFactor) M :=
    ⟨px,pe,pt,pb.le,pT,pη,by positivity,loss,pZ.le,pk.le,pC.le,nu,by positivity,pm.le,small,phase⟩
  intro l δ side lower upper angle n P waste s r start stop f anchors covers R adj work fin
    ν law total d bound q hd anglesP
  obtain ⟨i,rfl⟩ := axis_exists d
  have w : P.waste ≤ M * x ^ 18 := waste
  have budget : six (windows f) R (long f) (x ^ 2) (1 / x ^ 7) ν / ENNReal.ofReal (x ^ 18) ≤
      ENNReal.ofReal (2 * M + ε) := by
    have cost := (div_le_iff₀ (by positivity : 0 < x ^ 18)).mpr w
    exact total.trans (ENNReal.ofReal_le_ofReal (by linarith only [cost]))
  have estimates := app (by positivity) lower angle anchors R work
  have step : t * x ^ 12 ≤ x ^ 12 := mul_le_of_le_one_left (by positivity) (by linarith)
  have hp : 0 < δ := lt_of_lt_of_le (by positivity) lower
  have hs : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at angle; linarith [Real.pi_pos]
  obtain ⟨Y,cy,all⟩ := pair side lower angle w start stop adj estimates work
    (by positivity : 0 < t * x ^ 12) step i
  have pos := pl.trans_le hd.1
  have single := single_high pt lt hx top size lower hd anglesP
  let dir := across (axis i)
  let U' := normalized (x ^ 18) (peakCost (windows f) R (long f) (x ^ 2) (1 / x ^ 7) dir)
  let N' := normalized (x ^ 18) (returnCost (windows f) R (long f) ν dir)
  have ready (y : ℝ) (hy : y ∈ Icc 0 (x ^ 30)) (out : y ∉ Y) :
      let u := traceLine P.pinwheelCompletion δ dir y
      let g := fun t => magnitude P.pinwheelCompletion δ dir (y, t)
      Regular u g x a T η σ ∧
        (∀ a' b', Trials u g x M T ε σ a' b' → Direction a' ε q b' U' N') := by
    obtain ⟨reg,clip,follow⟩ := all y hy out
    refine ⟨reg,?_⟩
    intro a' b' trial
    obtain ⟨w',cost,S,G,line,flat,angles⟩ := follow a' b' trial
    exact direction_of_spans pe pos line.inner trial.1.1 budget (separate_span (f := f) (j := i)
      line acc err pv.le pos hd single slab angles flat lower upper nf fee w
      trial.1 cap cut slack pg sg start stop covers adj estimates work fin law bound clip budget)
  have cy' : volume Y ≤ ENNReal.ofReal (fraction M ε * x ^ 30) :=
    cy.trans (ENNReal.ofReal_le_ofReal (by linarith))
  constructor
  · obtain ⟨capB,pick⟩ := capped hp hs w (by linarith) (by linarith) adj estimates budget dir
    obtain ⟨y,hy,ny,ex⟩ := pick Y cy'
    have h := ready y hy ny
    exact h.2 a _ ⟨⟨ENNReal.toReal_nonneg,capB⟩,h.1.energy,ex⟩
  obtain ⟨c,pay,mc,nc,mean,X,cx,prof⟩ := onLines hp hs w (by linarith) (by linarith)
    adj estimates work budget dir
  have root : rootScale (x ^ 30) = x := by
    unfold rootScale
    rw [← Real.rpow_natCast_mul px.le]
    norm_num
  simp only [root]
  refine ⟨lower,upper,angle,T,η,σ,κ,pT,pη,ps,min_le_right ..,pkp,min_le_left ..,
    min_le_right ..,c,pay,mc,nc,mean,Y ∪ X,?_,?_⟩
  · refine (measure_union_le _ _).trans ((add_le_add cy' cx).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    linarith
  intro y hy out
  have h' := ready y hy (fun h => out (Or.inl h))
  exact ⟨h'.1,h'.2,prof y hy (fun h => out (Or.inr h))⟩

theorem board_families {a M lo hi H : ℝ} (ha : 0 < a) (hu : a < 1)
    (hm : 1 ≤ M) (pl : 0 < lo) : SpanFamilies a (tests M lo hi H) :=
  ((board_tests ha hu hm pl).supply_for ha (zero_lt_one.trans_le hm)).families ha

end SquarePacking.WastedSpace.SharpWaste.Typical
