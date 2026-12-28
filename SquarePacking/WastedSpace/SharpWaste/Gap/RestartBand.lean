module

public import SquarePacking.WastedSpace.SharpWaste.Gap.RestrictReading
public import SquarePacking.WastedSpace.SharpWaste.Gap.RestartFloor
public import SquarePacking.WastedSpace.SharpWaste.Gap.PhysicalFields
public import SquarePacking.WastedSpace.SharpWaste.Gap.RunBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Near saturation of one transverse restarted field
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real

open Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {p q y l u B H τ w z : ℝ}
variable {a b η ε σ e S ζ : ℝ} {positive : Bool}

def restartDifference (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) (p q w : ℝ) :=
  let g := restartField (windows f) R (long f) (axis j) p (q * (1 / x ^ 6))
  ∫⁻ z, flightError (axis j) (f j).flow w g z ∂flightMeasure (f j).flow w

theorem read_physical (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) (p b : ℝ) :
    reading (rowSignal f R j) p b =
      restartField (windows f) R (long f) (axis j) p b ∘ (axis j).physical := by
  funext z
  simp only [reading,rowSignal,Function.comp_apply,restartField,
    LinearIsometryEquiv.symm_apply_apply]

theorem RunBand.reliable (band : RunBand f R j p q y l u B H τ) (pp : 0 < p) :
    ∃ X : Set ℝ, MeasurableSet X ∧ volume X ≤ ENNReal.ofReal (18 * H) ∧
    ∀ z ∈ Icc l u, z ∉ X →
      Reliable P j (f j).flow (rowSignal f R (!j)) p (q * (1 / x ^ 6)) y τ z := by
  obtain ⟨_,_,X,mx,cx,get⟩ := band
  refine ⟨X,mx,cx,?_⟩
  intro z hz out
  obtain ⟨_,_,_,W,mw,cw,ok,_⟩ := get z hz out
  refine ⟨W,mw,cw,?_⟩
  intro t ht hi
  have mem := (high_mem pp hi).1
  exact ((ok t mem.2 ht mem).1.1.2.1).trans hi

set_option maxHeartbeats 800000 in
-- This proof identifies the two section coordinate systems and their physical field.
/-- The estimate for the transverse restarted field is obtained on
the same principal band as the longitudinal four-edge estimate.
The return field can be cut anywhere outside the swept paths. -/
theorem RunBand.restart_bound
    (band : RunBand f R j p q y l u (B * x ^ 12) (η * x ^ 24) (τ * x ^ 12))
    (sec : ClockSection P δ p x a b σ B w e positive (axis j) y l u)
    (budget : RunBudget f R p q (2 * (1 - b) / a ^ 2) σ η)
    (fields : FieldControl f R (!j) p q (2 * (1 - b) / a ^ 2) η)
    (hl : 0 ≤ L) (hp : 0 < δ) (cap : δ ≤ slopeCutoffAngle) (px : 2 ≤ x)
    (nq : 0 ≤ q) (pp : 0 < p) (sep : 2 * (q * (1 / x ^ 6)) < p) (nh : 0 ≤ η)
    (step : w ∈ Ioc 0 (x ^ 12)) (nt : 0 ≤ τ) (ne : 0 ≤ e)
    (pz : 0 < ζ) (sz : ζ ≤ 1 / 4) (se : σ ≤ ζ) (ce : e ≤ ζ) (small : e ≤ ζ ^ 2)
    (period : w * (a / x ^ 12) = ζ) (upper : (1 - cos p) * w ≤ ζ * (1 + ζ))
    (large : 1 / ζ ≤ x) (st : τ * x ^ 12 ≤ ζ * w)
    (wall : 2 * x ^ 5 ≤ ζ * ((p - 2 * (q * (1 / x ^ 6))) * w))
    (flux : (∫⁻ t, lineFlux ((axis (!j)).sectionVelocity (capVelocity P.pinwheelCompletion δ)) t)
      ≤ ENNReal.ofReal (ζ * x ^ 24))
    (paths : ∃ cost, EntryBudget P.pinwheelCompletion δ (axis j) (f j).flow r cost ∧
      ∃ W : Point → ℝ≥0∞, Measurable W ∧
        NeighborCost (f (!j)).flow (reading (rowSignal f R (!j)) p (q * (1 / x ^ 6)))
          P j p (2 * (w / x ^ 2)) w W ∧
      ∃ X : Set ℝ, MeasurableSet X ∧ volume X ≤ ENNReal.ofReal (ζ * x ^ 24) ∧
        ∀ z ∉ X, Safe (f j).flow cost y w (1 / x ^ 2) (w / x ^ 2) z ∧
          toll (f j).flow W y r z ≤ ENNReal.ofReal (x ^ 5)) :
    ∀ U : Set Point, MeasurableSet U → Swept (f j).flow y l u U →
    RestartEstimate p q x w (2 * (1 - b) / a ^ 2) η ζ
      (variationAt (f (!j)).flow
        (U.indicator (reading (rowSignal f R (!j)) p (q * (1 / x ^ 6)))) w) := by
  intro region mU sweep
  let F := (f j).flow
  let G := (f (!j)).flow
  let d := axis (!j)
  let V := rowSignal f R (!j)
  let b' := q * (1 / x ^ 6)
  let C := p - 2 * b'
  let g := reading V p b'
  have pc : 0 < C := sub_pos.mpr sep
  have hx : 1 ≤ x := by linarith
  have xx := zero_lt_one.trans_le hx
  have nb : 0 ≤ b' := by unfold b'; positivity
  have hs : δ ≤ π / 8 := by unfold slopeCutoffAngle at cap; linarith [pi_pos]
  obtain ⟨_,_,flow⟩ := packing_flow
  have reg := fun dir => (flow _ (P.pinwheelCompletion_disjoint hl hl) hp hs dir).1
  obtain ⟨hy,_,⟨_,_,_,_,_,len,_⟩,clock⟩ := sec
  have hy' : y ∈ Icc 0 L := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  obtain ⟨U,mu,cu,ticks⟩ := clock F budget.1
  obtain ⟨Y,my,cy,ok⟩ := band.reliable pp
  obtain ⟨cost,entry,W,mw,fee,X,mx,cx,safe⟩ := paths
  let E := ζ * x ^ 24 + (18 * (η * x ^ 24) + e * x ^ 24)
  have c : volume (X ∪ (Y ∪ U)) ≤ ENNReal.ofReal E := by
    apply (measure_union_le ..).trans
    refine (add_le_add cx ((measure_union_le ..).trans (add_le_add cy cu))).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  obtain ⟨_,_,_,_,_,loc⟩ := fields
  have mg : Measurable g := by
    unfold g V
    rw [read_physical]
    exact loc.1.comp d.physical.continuous.measurable
  have bound (z) : g z ∈ Icc 0 C :=
    ⟨mul_nonneg pc.le (le_min zero_le_one (le_max_left ..)),
      mul_le_of_le_one_right pc.le (min_le_left ..)⟩
  have fin : (∫⁻ z, ENNReal.ofReal (g z)) ≠ ∞ :=
    reading_finite (shortSet (windows f) (long f) d) (windows f) R nb sep
  have sh : 1 / x ^ 2 ≤ ζ := (div_le_iff₀ (by positivity)).mpr
    (((div_le_iff₀' pz).mp large).trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hx (by decide : 2 ≠ 0)) pz.le))
  have scale : C * (τ * x ^ 12) + 2 * x ^ 5 ≤ 2 * ζ * (C * w) := by
    change 2 * x ^ 5 ≤ ζ * (C * w) at wall
    linarith only [mul_le_mul_of_nonneg_left st pc.le,wall]
  let g' := reading (restrictSignal region V) p b'
  have eq : g' = region.indicator g := restrict_reading region V nb sep
  have mg' : Measurable g' := eq.symm ▸ mg.indicator mU
  have bound' (z) : g' z ∈ Icc 0 C := by
    rw [eq]
    by_cases hz : z ∈ region
    · rw [indicator_of_mem hz]
      exact bound z
    rw [indicator_of_notMem hz]
    exact ⟨le_rfl,pc.le⟩
  have fin' : (∫⁻ z, ENNReal.ofReal (g' z)) ≠ ∞ := by
    refine ne_top_of_le_ne_top fin (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_)
    rw [eq]
    exact indicator_le_self' (fun z _ => (bound z).1) z
  have test := signed_span entry (reg _) (reg _) hy' budget.1 budget.2.1 step.1
    (by positivity : 0 ≤ 1 / x ^ 2) (by linarith)
    (div_le_self step.1.le (one_le_pow₀ hx)) sep pz sz period upper small (by positivity)
    (by positivity) scale mw mg' (fee.restrict region nb sep) (mx.union (my.union mu))
    (by unfold E; positivity) c
    (fun z hz out =>
      ⟨(safe z (fun a => out (.inl a))).1,(safe z (fun a => out (.inl a))).2,
       (ok z hz (fun a => out (.inr (.inl a)))).restrict sweep hz,
       ticks z hz (fun a => out (.inr (.inr a)))⟩)
  have paid := paid_spans G (reg _) (speed_line hl hp hs (reg d)) mg'
    (fun z => (bound' z).1) (fun z => (bound' z).2) fin' (d := axis j) (positive := positive)
    (h := w) (y := y) test
  have width : (2 * (1 - b) / a ^ 2 - 54 * η - 9 * ζ) * x ^ 24 ≤ u - l - 2 * w - 3 * E := by
    have len' : 2 * (1 - b) / a ^ 2 - ζ ≤ (u - l) / x ^ 24 :=
      by linarith only [(abs_le.mp len).1,se]
    have sw : w ≤ ζ * x ^ 24 := by
      have a' := (div_le_iff₀' pz).mp (large.trans (le_self_pow₀ hx (by decide : 12 ≠ 0)))
      apply step.2.trans
      linarith only [mul_le_mul_of_nonneg_right a' (pow_nonneg xx.le 12)]
    unfold E
    linarith only [(le_div_iff₀ (by positivity)).mp len',sw,
      mul_le_mul_of_nonneg_right ce (pow_nonneg xx.le 24)]
  unfold RestartEstimate
  apply (mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal width)
    (ENNReal.ofReal ((1 - 4 * ζ) * (C * w)))) 4).trans
  apply paid.trans
  rw [eq,flightTax,abs_of_pos step.1]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith only [sh]))
    (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right
      (mul_le_mul_right (mul_le_mul_right flux _) _) _)) _)

/-- A single pair of samples gives the lower estimate after every
measurable restriction retaining the swept paths. -/
def SweptFloor (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z)
    (R : Index f → Work) (j : Bool) (y l u p q w S η ζ : ℝ) :=
  ∀ U : Set Point, MeasurableSet U → Swept (f j).flow y l u U →
    restartFloor p q x w S η ζ ≤ variationAt (f (!j)).flow
      (U.indicator (reading (rowSignal f R (!j)) p (q * (1 / x ^ 6)))) w

theorem SweptFloor.total {S : ℝ} (test : SweptFloor f R j y l u p q w S η ζ) :
    restartFloor p q x w S η ζ ≤ restartDifference f R (!j) p q w := by
  have le := test univ MeasurableSet.univ (fun _ _ _ => mem_univ _)
  rw [indicator_univ,read_physical] at le
  exact le

end SquarePacking.WastedSpace.SharpWaste.Gap
