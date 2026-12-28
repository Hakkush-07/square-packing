module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Agreement and near-equality on the very same families
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Spans.Joint ThreeAngles

private def extra (M lo hi H q : ℝ) : Specification where
  bound := M
  test := by
    intro n L δ P ι i Q R flag W μ _ _ _ ε _
    exact ∀ d ∈ Icc lo hi, HighAt P H d → SameWindows Q R flag W μ d q ε

/-- The agreement estimate and the equality tests can use a common
choice of all parameters, including the comparison threshold. -/
theorem paired_tests {a M lo hi H q : ℝ} (ha : 0 < a) (hu : a < 1)
    (hm : 1 ≤ M) (pq : 0 < q) (sq : 4 * q ≤ lo) :
    MatchedTests a (paired M lo hi H q) := by
  intro ε pe
  let t := min (q / 8) 1
  have pt : 0 < t := lt_min (by positivity) zero_lt_one
  have st : t ≤ q / 8 := min_le_left ..
  have su : t ≤ 1 := min_le_right ..
  have pl : 0 < lo := by linarith
  have pm := zero_lt_one.trans_le hm
  obtain ⟨V,F,V',C,pv,pf,pv',pc,approx⟩ := matched_approximations
  filter_upwards [Typical.board_tests (hi := hi) (H := H) ha hu hm pl ε pe,
    stages_ready (show 0 < ε * q / 3 by positivity) pt (hi+q) M] with j supply stage
  obtain ⟨large,cap,_,floor,low⟩ := stage
  let k := (j : ℝ)
  have pk : 0 < k := by unfold k; linarith
  have pg : 0 < k⁻¹ := by positivity
  have sg : k⁻¹ ≤ 1 / 10 := by
    rw [← one_div k]
    exact one_div_le_one_div_of_le (by norm_num) large
  have nf : 0 ≤ k⁻¹ ^ 4 := by positivity
  have fine : 48 * k⁻¹ ^ 4 * ((diskArea 200).toReal * M) ≤ ε * q := by
    unfold k
    linarith only [low]
  intro K J A ρ D h pK pJ pA pr pD ph τ pτ
  obtain ⟨α',pa',sa',cut,price⟩ := shift_accuracy pt pτ floor F (k ^ 3)
  obtain ⟨m,α,big,pa,sa,old⟩ := supply K J A ρ D h pK pJ pA pr pD ph α' pa'
  refine ⟨m,α,big,pa,sa.trans sa',?_⟩
  intro B Z pB pZ
  let U := missingPrice M B (k ^ 3)
  have nu : 0 ≤ U := by unfold U missingPrice; positivity
  obtain ⟨Y,G,py,pg',leaf⟩ := leaf_agreement pm (by linarith : 0 < m) pa pc.le nu pk.le pe
  have shape := approx pK pa (by positivity : 0 < k ^ 3) pk.le pD sg nf
  have add : ∀ᶠ l : ℕ in atTop,
      let L := (l : ℝ) + a
      TestBoard (extra M lo hi H q) a ε k K J A ρ D h m α B Z
        (rootScale L) L (L ^ (-(1 / 20) : ℝ)) := by
    apply test_board_scale ha
    filter_upwards [leaf,shape,price,label_scale pq pe nf fine G Z pg'.le pZ.le,
      eventually_ge_atTop 1,eventually_ge_atTop hi,eventually_ge_atTop (H / (q / 4)),
      eventually_ge_atTop (4 / q),eventually_gt_atTop (D + Y),
      eventually_ge_atTop (9 * C * ((diskArea 200).toReal * M))]
      with x use app slack labels hx top size wide thin ample
    intro l δ side lower upper angle n P waste s r start stop f anchors covers R adj work fin
      ν law total d bound v hd high
    have px := zero_lt_one.trans_le hx
    have hl : 0 ≤ x ^ 30 := by positivity
    have raw : P.waste ≤ M * x ^ 18 := waste
    have scale := single_high (show 0 < q / 4 by positivity) (by linarith : q / 4 ≤ lo)
      hx top size lower hd high
    have acc : 3 * α ≤ 2 * t := by linarith only [sa,cut]
    obtain ⟨tiny,sep,bottom,edge,err⟩ := cutoffs pq sq st pt su acc hd cap px wide
    have test := (slack_mono sa).trans (slack.trans err)
    have pb : 0 < q * (1 / x ^ 6) := by positivity
    have ds : (D + Y) * (1 / x ^ 3) < δ := by
      apply lt_of_lt_of_le _ lower
      field_simp
      exact thin
    have hd' : 0 < δ := lt_of_lt_of_le (by positivity) lower
    have hs : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at angle; linarith [Real.pi_pos]
    have shape' := app hl lower angle anchors R work
    have hs' : s ≤ -4 := by linarith
    have he' : x ^ 30 + 5 ≤ r := by linarith
    have sel := selection f (sq_nonneg x) pg sg hs' he' adj
    have pieces' (dir : Bool) : RowPieces f R dir := by
      obtain ⟨η,κ,ready⟩ := work
      exact short_pieces (Joint.parallel f) ready (P.pinwheelCompletion_disjoint hl hl) hd' hs
        pk.le (by positivity) sel (axis dir)
    refine ⟨x,s,r,m,α,k ^ 3,k,K,J,A,ρ,k⁻¹ ^ 4,D,h,k⁻¹,Z,hx,rfl,rfl,rfl,
      f,R,Equiv.refl _,fun i => ⟨rfl,rfl,rfl⟩,lower,angle,by linarith,he',
      sg,adj,⟨work,fin,pieces',fun dir => excess_cap pc.le hx ample hl hd' raw
        (pieces' dir) work (shape' dir).2.2⟩,?_⟩
    intro dir
    obtain ⟨η,κ,ready⟩ := work
    have pieces := pieces' (!dir)
    obtain ⟨X,mx,cx,paths⟩ := use raw lower angle hs' he' nf sg pK pD ds pieces adj
      ⟨η,κ,ready⟩ covers (shape' (!dir)).2.2 scale (tiny.trans (by linarith)) sep
      (by linarith) bottom edge test
    refine ⟨X,mx,cx,?_⟩
    intro y hy
    obtain ⟨V,mv,cv,ok⟩ := paths y hy
    refine ⟨V,mv,cv.trans (labels _ _ (by rw [div_eq_mul_one_div]) (P.waste_nonneg hl hl) raw),?_⟩
    intro u hu out z hz pos keep
    exact ok u hu out z hz pos keep _ (by positivity) tiny
  filter_upwards [old B Z pB pZ,add] with l base more
  intro L n P w s r start stop f anchors covers R adj work fin ν law total d bound
  exact ⟨base P w s r start stop f anchors covers R adj work fin ν law total d bound,
    more P w s r start stop f anchors covers R adj work fin ν law total d bound⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
