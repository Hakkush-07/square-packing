module

public import SquarePacking.WastedSpace.SharpWaste.Gap.WasteScale
public import SquarePacking.WastedSpace.SharpWaste.Gap.ClockRetest
public import SquarePacking.WastedSpace.SharpWaste.Gap.PhysicalLock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing the variation and occupation scales before the sampling mesh -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

namespace TraceGrid

private theorem choose_step {a S d θ H G : ℝ} (pa : 0 < a) (ps : 0 < S)
    (pd : 0 < d) (pt : 0 < θ) (nh : 0 ≤ H) (ng : 0 ≤ G) :
    ∃ m : ℕ, let η : ℝ := 10 * (S + 1) / m
             4 ≤ m ∧ 1 ≤ m * a ∧ 1 / (m * a) ≤ d / 8 ∧
               η ≤ 1 ∧ η ≤ θ ∧ H * η ≤ θ ∧ G * η ≤ θ := by
  let T := min 1 (θ / (1 + H + G))
  have pos : 0 < T := by unfold T; positivity
  have grow : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨m,hm,large,fit,cost⟩ := ((eventually_ge_atTop 4).and
    ((grow.eventually (eventually_ge_atTop (1 / a))).and
    ((grow.eventually (eventually_ge_atTop ((8 / d) / a))).and
      (grow.eventually (eventually_ge_atTop (10 * (S + 1) / T)))))).exists
  have pm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let η : ℝ := 10 * (S + 1) / m
  have pn : 0 < η := by unfold η; positivity
  have small : η ≤ T := (div_le_iff₀ pm).mpr ((div_le_iff₀' pos).mp cost)
  have paid := (le_div_iff₀ (by positivity : 0 < 1 + H + G)).mp (small.trans (min_le_right ..))
  refine ⟨m,hm,(div_le_iff₀ pa).mp large,?_,small.trans (min_le_left ..),?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [(div_le_iff₀ pd).mp ((div_le_iff₀ pa).mp fit)]
  change η ≤ θ ∧ H * η ≤ θ ∧ G * η ≤ θ
  constructor
  · linarith only [paid,mul_nonneg nh pn.le,mul_nonneg ng pn.le]
  constructor <;> linarith only [paid,pn,mul_nonneg nh pn.le,mul_nonneg ng pn.le]

/-- The phase tolerance κ and the normalized patch size d are given.
Choose a separate occupation tolerance ν and an upper bound on the
fine-mesh errors. These choices work for every sufficiently large board
and every sampled family with those errors, including a varying angle. -/
theorem waste_scales {r₀ B C d Z₀ κ : ℝ} (hu : r₀ < 1) (big : 1 ≤ B)
    (pc : 0 < C) (pd : 0 < d) (pz : 0 < Z₀) (pk : 0 < κ) :
    let a := optimizer r₀
    let S := 2 * (1 - r₀) / a ^ 2
    ∃ ν ∈ Ioc 0 κ, ∃ ε > (0 : ℝ), ∀ q ∈ Ioc 0 ε, ∀ᶠ x : ℝ in atTop,
    ∀ {n : ℕ} {L s r δ M α N k K J A ρ ξ D h γ Z : ℝ} {P : Packing (Fin n) L L}
      {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z} {R : Index f → Work}
      {p σ e η β : ℝ} {positive : Bool},
      1 ≤ L → x = rootScale L → P.waste ≤ C * x ^ 18 → 0 < δ → δ ≤ slopeCutoffAngle →
      0 < p → |β| = p → σ ∈ Ioc 0 e → e ∈ Ioc 0 ε → η ≤ ε →
      ClockBoard P δ p x a r₀ q B σ e positive → RunBudget f R p q S σ η →
      let D' := d * x ^ 12
      let W := Z₀ * x ^ 24
      ∃ B₀ ≥ (0 : ℝ), WasteControl f R p q S σ D' W (ν ^ 3 * (D' * W) / 14) B₀ ∧
        686 * B₀ ≤ lineThreshold β * (κ ^ 3 * W) := by
  intro a S
  have pa : 0 < a := optimizer_pos hu
  have ps : 0 < S := by unfold S; have := sub_pos.mpr hu; positivity
  let c := √(2 * a) / 2
  let H := 2 * √(2 * a)
  let θ := frameFactor * (c / 2) * (κ ^ 3 * Z₀) / (686 * 33)
  have pf := frameFactor_pos
  have ph : 0 < H := by unfold H; positivity
  have pt : 0 < θ := by unfold θ c; positivity
  obtain ⟨m,four,ma,step,unit,cheap,loss,labels⟩ := choose_step pa ps pd pt
    (by unfold highFactor; positivity : 0 ≤ highFactor S H)
    (by unfold labelFactor; positivity : 0 ≤ labelFactor H (13 * Z₀ + 1) 0 0)
  let η₀ : ℝ := 10 * (S + 1) / m
  have pm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have pn : 0 < η₀ := by unfold η₀; positivity
  have nz : (1 / (m : ℝ)) ∈ Icc 0 η₀ :=
    ⟨by positivity,div_le_div_of_nonneg_right (by linarith) pm.le⟩
  obtain ⟨ε₀,pe,applyStep⟩ := retest_floors hu big pc four ma
  let ν := min (min κ 1) (θ / (m * a) / (2 * H * (d * Z₀ + 1)))
  have pv : 0 < ν := by unfold ν; positivity
  have fee : 2 * H * (d * Z₀ + 1) * ν ≤ θ / (m * a) :=
    (le_div_iff₀' (by positivity)).mp (min_le_right ..)
  let ε := min ε₀ (min ν η₀)
  have cut : ε ≤ ε₀ := min_le_left ..
  have small : ε ≤ ν := (min_le_right ..).trans (min_le_left ..)
  have fine : ε ≤ η₀ := (min_le_right ..).trans (min_le_right ..)
  refine ⟨ν,⟨pv,(min_le_left ..).trans (min_le_left ..)⟩,ε,by unfold ε; positivity,?_⟩
  intro q hq
  filter_upwards [applyStep q ⟨hq.1,hq.2.trans cut⟩,eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (1 / η₀),eventually_ge_atTop (48 / d)] with x get hx paid wide
  intro n L s r δ M α N k K J A ρ ξ D h γ Z P f R p σ e η β positive
    hl scale waste hp cap pp eq cs ce width clock run D' W
  obtain ⟨coarse,sep,lower,flow⟩ := get hl scale waste hp cap pp cs ⟨ce.1,ce.2.trans cut⟩
    (width.trans fine) clock run
  have se := cs.2.trans ce.2
  refine ⟨33 * θ * x ^ 18,by positivity,?_,?_⟩
  · exact WasteControl.of_retest hl scale hx pm pa pd pz ps.le pn unit paid step wide
      ⟨cs.1.le,se.trans small⟩ ((min_le_left ..).trans (min_le_right ..)) (se.trans fine)
      nz hq.1.le pp clock.1.2 fee cheap loss labels coarse sep flow lower
  rw [lineThreshold,eq]
  unfold θ W
  linarith only [mul_le_mul_of_nonneg_right (show c ≤ p * x ^ 6 from clock.1.1)
    (show 0 ≤ frameFactor * κ ^ 3 * Z₀ * x ^ 18 by positivity)]

end TraceGrid

end SquarePacking.WastedSpace.SharpWaste.Gap
