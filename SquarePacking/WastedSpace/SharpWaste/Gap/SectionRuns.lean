module

public import SquarePacking.WastedSpace.SharpWaste.Gap.RunBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous control of widths, intervals and discarded times
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real Spans.Joint

/-- A single constant absorbs transport, labels, and the two end margins.
The two time errors are scaled in x^12 and the label error in x^24. -/
theorem section_runs :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work}
    {j : Bool} {p q a b y l u B η τ t σ ε e step : ℝ} {positive : Bool},
    0 ≤ L → 0 < δ → δ ≤ slopeCutoffAngle → 0 < x → 0 < a → b < 1 →
    0 < p → p * x ^ 6 ∈ Icc (√(2 * a) / 2) (2 * √(2 * a)) →
    0 < q → 4 * q ≤ √(2 * a) / 2 → 0 < B → B * x ^ 12 ≤ L / 8 →
    0 < η → 0 < τ → τ < 2 * B → 0 < t → 4 * a * τ < t →
    0 < σ → σ ≤ 1 → σ ≤ η → t * (2 * (1 - b) / a ^ 2 + 1) + e ≤ η →
    σ * x ^ 24 + C * P.waste + 3 * (3 * σ * x ^ 36 + P.waste) / (τ * x ^ 12) ≤ η * x ^ 24 →
    RunBudget f R p q (2 * (1 - b) / a ^ 2) σ η →
    ClockSection P δ p x a b σ B step ε positive (axis j) y l u →
    ShortSpans P δ p x y l u t e (axis j) →
    RunBand f R j p q y l u (B * x ^ 12) (η * x ^ 24) (τ * x ^ 12) := by
  obtain ⟨V,pv,travel⟩ := uniform_travel
  obtain ⟨J',pj,entry⟩ := label_budget
  obtain ⟨C,pc,leaf⟩ := leaf_errors
  refine ⟨C + J' + 4 * V,by positivity,?_⟩
  intro n L x s r δ M α N k K J A ρ ξ D h γ Z P f R j p q a b y l u B η τ t σ ε e step
    positive hl hp cap px pa ub pp hd pq sq pB big pη pt st pw lim ps one se fit fee budget
    sec short
  obtain ⟨hy,buffer,⟨_,nl,lu,ul,_,len,_⟩,_⟩ := sec
  obtain ⟨start,stop,adj,_,_,both,peak,_⟩ := budget
  have hs : δ ≤ π / 8 := by unfold slopeCutoffAngle at cap; linarith [pi_pos]
  have nw := P.waste_nonneg hl hl
  have loss : 0 ≤ 3 * (3 * σ * x ^ 36 + P.waste) / (τ * x ^ 12) := by positivity
  have bound : (C + J' + 4 * V) * P.waste ≤ η * x ^ 24 :=
    by linarith only [fee,loss,show 0 ≤ σ * x ^ 24 by positivity]
  have border : 4 * (V * P.waste) ≤ η * x ^ 24 := by
    linarith only [bound,mul_nonneg pc.le nw,mul_nonneg pj.le nw]
  obtain ⟨cost,g,small⟩ := entry P hl hp cap (axis j) (r := r) (f j).flow
    (by linarith) (by linarith)
  have mass : (∫ z, cost z) ≤ η * x ^ 24 := by
    linarith only [small,bound,mul_nonneg pc.le nw,mul_nonneg pv.le nw]
  have pe : 0 < τ * x ^ 12 := by positivity
  obtain ⟨T,⟨mt,ct,width⟩,get⟩ := leaf hl hp cap start stop ps.le pe both j
  have fixle := ENNReal.ofReal_le_ofReal (show σ * x ^ 24 + C * P.waste ≤ η * x ^ 24 by
    linarith only [fee,loss,mul_nonneg pj.le nw,mul_nonneg pv.le nw])
  have fixed : FixedLabels (f j).flow (f (!j)).flow L (η * x ^ 24) T :=
    ⟨mt,ct.trans fixle,fun z => (width z).trans fixle⟩
  have large := (div_le_iff₀ (by positivity : 0 < x ^ 6)).mpr hd.1
  obtain ⟨U,_,cu,ok⟩ := get y ⟨by linarith [hy.1],by linarith [hy.2]⟩ _
    (strip_measurable P (axis j) p y (B * x ^ 12)) (strip_cost pp large buffer)
  have limit := cu.trans (ENNReal.ofReal_le_ofReal (show
      σ * x ^ 24 + C * P.waste + 3 * (3 * σ * x ^ 36 + P.waste) / (τ * x ^ 12) ≤ η * x ^ 24 by
    linarith only [fee,mul_nonneg pj.le nw,mul_nonneg pv.le nw]))
  let S := 2 * (1 - b) / a ^ 2
  have ps' : 0 < S := by unfold S; have := sub_pos.mpr ub; positivity
  have length : S * x ^ 24 ≤ u - l + η * x ^ 24 := by
    have w : S - η ≤ (u - l) / x ^ 24 := by unfold S; linarith [(abs_le.mp len).1]
    linarith only [(le_div_iff₀ (by positivity)).mp w]
  have size : t * (u - l) + e * x ^ 24 ≤ η * x ^ 24 := by
    have z : u - l ≤ (S + 1) * x ^ 24 :=
      (div_le_iff₀ (by positivity)).mp (by unfold S; linarith [(abs_le.mp len).2])
    change t * (S + 1) + e ≤ η at fit
    linarith only [mul_le_mul_of_nonneg_left z pw.le,
      mul_le_mul_of_nonneg_right fit (by positivity : 0 ≤ x ^ 24)]
  obtain ⟨U',mu,cu',regular⟩ := reserve_both nl ul (by positivity) border
    (travel P hl hp hs (f j).flow) start short size (time_reserve pa px pp hd.2 pt lim) limit
  have sep : 2 * (q * (1 / x ^ 6)) < p := by
    have h' := sq.trans hd.1
    field_simp
    linarith
  have room : Icc (y - B * x ^ 12) (y + B * x ^ 12) ⊆ Icc 0 L :=
    Icc_subset_Icc (by linarith [hy.1]) (by linarith [hy.2])
  apply select_runs hl hp hs px ps' (by positivity) pe pq sep
    (by linarith only [mul_lt_mul_of_pos_right st (by positivity : 0 < x ^ 12)])
    room length start stop adj g mass (peak j) fixed mu cu'
  intro z hz out
  obtain ⟨bz,free,inside,wide⟩ := regular z hz out
  have eq : p * x ^ 6 * (1 / x ^ 6) = p := by field_simp
  rw [eq] at ok
  exact ⟨inside,wide,ok z bz free⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
