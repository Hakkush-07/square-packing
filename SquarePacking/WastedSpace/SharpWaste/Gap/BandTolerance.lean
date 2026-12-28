module

public import SquarePacking.WastedSpace.SharpWaste.Gap.BandRestore
import Mathlib.Tactic.Linarith

/-! # Fixing the band error before the board and the test regions -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Spans Typical ThreeAngles Spans.Joint

variable {L S a M H ε c D : ℝ}

/-- Uniformity includes the position of the band and arbitrary measurable
subsets. The low taper is twice the bound on the low inclinations. -/
def LowBands {n : ℕ} (P : Packing (Fin n) L L) (x a H ε : ℝ) :=
  ∀ (j : Bool) (b y : ℝ) (Y : Set Point), MeasurableSet Y → (∀ z ∈ Y, ‖z‖ ≤ b) →
    (∀ z ∈ Y, |z.1 - y| ≤ H * x ^ 24) →
    velocityMass P.pinwheelCompletion (slopeWeight (2 * (2 * a / x ^ 12))) (axis j) Y ≤
      ENNReal.ofReal (ε * x ^ 18)

theorem derivative_scaled {x σ u θ e W h l : ℝ}
    (root : L ^ (3 / 5 : ℝ) = x ^ 18)
    (ns : σ ∈ Icc 0 θ) (st : θ ≤ 1) (pu : 0 < u) (ne : 0 ≤ e)
    (nh : 0 ≤ h) (nl : 0 ≤ l) (nw : 0 ≤ W) (waste : W ≤ M * x ^ 18)
    {U V : ℝ≥0∞} (hi : U ≤ ENNReal.ofReal (h * θ * x ^ 18))
    (lo : V ≤ ENNReal.ofReal (l * θ * x ^ 18)) :
    derivativeCost L σ u e W U V ≤
      ENNReal.ofReal ((2 / u ^ 2 * (9 + 3 * (h + l)) * θ + e / 2 * M) * x ^ 18) := by
  have sn := ns.1
  have nt := sn.trans ns.2
  unfold derivativeCost
  rw [root]
  apply (add_le_add (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right
    (add_le_add hi lo) (ENNReal.ofReal (2 + σ)))) (ENNReal.ofReal (2 / u ^ 2))) le_rfl).trans
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ h * θ * x ^ 18) (by positivity),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 + σ),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  trans 2 / u ^ 2 * (9 * θ * x ^ 18 + 3 * (h * θ * x ^ 18 + l * θ * x ^ 18)) +
    e / 2 * (M * x ^ 18)
  · gcongr <;> linarith [ns.2]
  exact le_of_eq (by ring)

/-- A single smallness threshold works for both directions and all bands.
The mesh, the angular cutoff and the board need not be chosen together. -/
theorem band_tolerance (pa : 0 < a) (pc : 0 < c) (pd : 0 < D) (pm : 0 < M)
    (ph : 0 ≤ H) (ps : 0 ≤ S) (pe : 0 < ε) :
    ∃ θ ∈ Ioc (0 : ℝ) 1,
    ∀ {n : ℕ} {L x s r δ A α N k K J B ρ ξ F h γ Z p q σ η w e ζ : ℝ}
      {P : Packing (Fin n) L L} {f : Matched P x s r δ A α N k K J B ρ ξ F h γ Z}
      {R : Index f → Work}, RunBudget f R p q S σ η →
      0 ≤ L → L ^ (3 / 5 : ℝ) = x ^ 18 → 1 ≤ x → 1 / θ ≤ x → P.waste ≤ M * x ^ 18 →
      0 < δ → δ ≤ slopeCutoffAngle → 0 ≤ q → 2 * (q * (1 / x ^ 6)) < p →
      p * x ^ 6 ∈ Icc c D → SingleHigh P.pinwheelCompletion δ (2 * a / x ^ 12) p →
      2 * (2 * a / x ^ 12) ≤ p → 3 * (2 * a / x ^ 12) ≤ q * (1 / x ^ 6) →
      σ ∈ Icc 0 θ → η ∈ Icc 0 θ → e ∈ Icc 0 θ → ζ ∈ Icc 0 θ → 0 < w →
      (∀ j, longFloor p q x w S η e ≤ longDifference f R j p q w ∧
        restartFloor p q x w S η ζ ≤ restartDifference f R j p q w) →
      LowBands P x a H ε := by
  let ε' := ε / M
  have pt : 0 < ε' := by unfold ε'; positivity
  obtain ⟨u,C,V,pu,pC,pV,applyBand⟩ := low_band pt
  let h := highFactor S D
  let l := labelFactor D H V M
  let d := restoreFactor C a c M
  have nh : 0 ≤ h := by unfold h highFactor; positivity
  have nl : 0 ≤ l := by unfold l labelFactor; positivity
  have nd : 0 ≤ d := by unfold d restoreFactor; positivity
  let K := d + 2 / u ^ 2 * (9 + 3 * (h + l))
  have pk : 0 < K := by unfold K; positivity
  let θ := min (1 / 64) (min u (ε / 2 / K))
  have pθ : 0 < θ := by unfold θ; positivity
  have sθ : θ ≤ 1 / 64 := min_le_left ..
  have st : θ ≤ 1 := by linarith
  have tu : θ ≤ u := (min_le_right ..).trans (min_le_left ..)
  have tk : K * θ ≤ ε / 2 :=
    (le_div_iff₀' pk).mp ((min_le_right ..).trans (min_le_right ..))
  refine ⟨θ,⟨pθ,st⟩,?_⟩
  intro n L x s r δ A α N k K' J B ρ ξ F v γ Z p q σ η w e ζ P f R budget
    hl root hx big waste hp cap nq sep height single small cut ns nη ne nz pw lower
    j b y Y my bd band
  have positive := zero_lt_one.trans_le hx
  have pp : 0 < p := lt_of_le_of_lt (by positivity) sep
  have ht : 0 < 2 * a / x ^ 12 := by positivity
  have nw := P.waste_nonneg hl hl
  have loss := mesh_scaled hx pθ st big ps nη ne nz pw nq sep height.2
  apply (applyBand budget hl hp cap sep ns.1 (ns.2.trans tu) (ns.2.trans sθ)
    single ht.le (by linarith only [ht,small]) cut (by positivity) le_rfl small pw
    j _ (lower j).1 (lower j).2 loss Y my bd band).trans
  have first := restore_scaled hx pθ big pa pc height.1 small pC.le pm.le nw waste
  have second := derivative_scaled root ns st pu pt.le nh nl nw waste le_rfl
    (labels_scaled hx pθ big ns ph pV.le pm.le pp.le height.2 nw waste)
  apply (add_le_add first second).trans
  change ENNReal.ofReal (d * θ * x ^ 18) + _ ≤ _
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have e : ε' * M = ε := div_mul_cancel₀ _ pm.ne'
  unfold K at tk
  linarith only [mul_le_mul_of_nonneg_right tk
    (show 0 ≤ x ^ 18 from by positivity),congrArg (fun t => t * x ^ 18) e]

end SquarePacking.WastedSpace.SharpWaste.Gap
