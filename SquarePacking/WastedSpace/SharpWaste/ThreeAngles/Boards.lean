module

public import SquarePacking.WastedSpace.SharpWaste.ThreeAngles.SampleCap
public import SquarePacking.WastedSpace.SharpWaste.ThreeAngles.Directions
public import SquarePacking.WastedSpace.SharpWaste.Spans.AllSpans
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous tests at any fixed waste bound

Choose the windows before inspecting the largest tilt. The same
measures serve both tests, both spans, and both directions.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.ThreeAngles

open Spans Charging Filter Spans.Joint

def testsFor (M lo hi H : ℝ) : Specification where
  bound := M
  test := by
    intro n L δ P ι i Q R long W μ ν j r ε E
    exact ∀ d ∈ Icc lo hi, HighAt P H d →
      ∃ b ∈ Icc 0 (normalized E (baseCost Q R long W μ j)), TileCap P b ε ∧
        Direction r ε d b (normalized E (peakCost Q R long W μ j))
          (normalized E (returnCost Q R long ν j))

theorem separate_tests {a M lo hi H : ℝ} (ha : 0 < a) (hu : a < 1)
    (hm : 1 ≤ M) (pl : 0 < lo) : MatchedTests a (testsFor M lo hi H) := by
  intro ε pe
  have pm := zero_lt_one.trans_le hm
  let σ := min (tolerance ε / 80) ((1 - a) / 20)
  have ps : 0 < σ := lt_min (div_pos (tolerance_pos pe) (by norm_num)) (by linarith)
  have loss : 5 * (2 * (2 * σ)) ≤ tolerance ε / 4 := by
    linarith only [show σ ≤ tolerance ε / 80 from min_le_left ..]
  have enough : 6 * (2 * σ) < 2 * (1 - a) := by
    linarith only [hu,show σ ≤ (1 - a) / 20 from min_le_right ..]
  obtain ⟨V,F,V',C,pv,_,pv',pC,approx⟩ := matched_approximations
  obtain ⟨T,η,B,pb,pT,pη,_,pairs⟩ := comparison_pairs ha hu hm pe ps pv pv'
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
  have get := pairs (by norm_num : (0 : ℝ) < 10) pα mpos (by positivity : 0 < t / 3)
    nf low sg pZ.le pK pD
  have pr := rawFactor_pos
  have limit := choose_scale (η := η) pl pt room T (4 * (2 * (2 * σ)) / η ^ 2) Z b C U
    (V + 2 * rawFactor)
  apply test_board_scale ha
  filter_upwards [shape,get,limit,slabs,price,small_phase B,eventually_ge_atTop 1,
    eventually_ge_atTop hi,eventually_ge_atTop (H / t),
    eventually_ge_atTop (rawFactor / min ε (η / 2)),
    (tendsto_pow_atTop (by decide : 11 ≠ 0)).eventually (eventually_ge_atTop (T ^ 2 / (2 * σ)))]
      with x app pair err slab slack phase hx top size large enoughRoom
  have px := zero_lt_one.trans_le hx
  have acc : Parameters x ε t B T η (2 * (2 * σ)) Z b C U (V + 2 * rawFactor) M :=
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
  obtain ⟨base,y,w',cost,S,G,line,holes,clip,flat,angles⟩ :=
    pair (Offset.fixed ha side) lower angle w start stop adj estimates work budget
      (by positivity : 0 < t * x ^ 12) step i
  have pos := pl.trans_le hd.1
  have single := single_high pt lt hx top size lower hd anglesP
  obtain ⟨b',hb,tile,G',sub,line'⟩ := sample_cap line holes pe (by positivity)
    ENNReal.toReal_nonneg enough large enoughRoom (by positivity) single
  refine ⟨b',hb,tile,?_⟩
  exact direction_of_spans pe pos line'.inner hb.1 budget (separate_span (f := f) (j := i)
    line' acc err pv.le pos hd single slab (fun z hz => angles z (sub hz))
    (fun z hz => flat z (sub hz)) lower upper nf fee w
    ⟨hb.1,hb.2.trans base⟩ cap cut slack pg sg start stop covers adj estimates work fin
    law bound clip budget)

theorem separate_families {a M lo hi H : ℝ} (ha : 0 < a) (hu : a < 1)
    (hm : 1 ≤ M) (pl : 0 < lo) : SpanFamilies a (testsFor M lo hi H) :=
  ((separate_tests ha hu hm pl).supply_for ha (zero_lt_one.trans_le hm)).families ha

end SquarePacking.WastedSpace.SharpWaste.ThreeAngles
