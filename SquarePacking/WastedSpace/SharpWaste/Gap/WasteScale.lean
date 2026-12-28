module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceWaste
public import SquarePacking.WastedSpace.SharpWaste.Gap.BandScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Putting the three local waste costs on the same scale -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work}
    {p q S σ η : ℝ}

namespace TraceGrid

private theorem tube_oscillation {d C m a ν θ H : ℝ} (px : 0 < x)
    (pd : 0 < d) (pc : 0 < C) (ns : σ ∈ Icc 0 ν)
    (small : ν ≤ 1) (nq : 0 ≤ q) (sep : 2 * (q * (1 / x ^ 6)) < p)
    (height : p * x ^ 6 ≤ H) (fee : 2 * H * (d * C + 1) * ν ≤ θ / (m * a)) :
    2 * (p - 2 * (q * (1 / x ^ 6))) *
      (ν ^ 3 * (d * x ^ 12 * (C * x ^ 24)) / 14 + σ * x ^ 36) ≤
      x ^ 12 / (m * a) * (θ * x ^ 18) := by
  have nv := ns.1.trans ns.2
  have nk := sub_nonneg.mpr sep.le
  have scaled : (p - 2 * (q * (1 / x ^ 6))) * x ^ 6 ≤ H :=
    (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)).trans height
  have total : ν ^ 3 * (d * x ^ 12 * (C * x ^ 24)) / 14 + σ * x ^ 36 ≤
      (d * C + 1) * ν * (x ^ 6 * x ^ 30) := by
    have le := pow_le_of_le_one nv small (by decide : 3 ≠ 0)
    linarith only [mul_le_mul_of_nonneg_right (show ν ^ 3 ≤ 14 * ν by linarith)
      (show 0 ≤ d * C * x ^ 36 by positivity),
      mul_le_mul_of_nonneg_right ns.2 (pow_nonneg px.le 36)]
  apply (mul_le_mul_of_nonneg_left total (by positivity : 0 ≤ 2 *
    (p - 2 * (q * (1 / x ^ 6))))).trans
  rw [show x ^ 12 / (m * a) * (θ * x ^ 18) = θ / (m * a) * x ^ 30 by ring]
  linarith only [mul_le_mul_of_nonneg_right fee (pow_nonneg px.le 30),
    mul_le_mul_of_nonneg_right scaled (show 0 ≤ (d * C + 1) * ν * x ^ 30 by positivity)]

/-- A small exceptional fraction controls the two deviations. The field
loss and projected boxes use their respective normalized estimates. -/
theorem WasteControl.of_retest {d C m a ν θ H ζ : ℝ}
    (hl : 1 ≤ L) (scale : x = rootScale L) (hx : 1 ≤ x) (pm : 0 < m)
    (pa : 0 < a) (pd : 0 < d) (pc : 0 < C) (ps : 0 ≤ S)
    (pn : 0 < η) (one : η ≤ 1) (big : 1 / η ≤ x)
    (step : 1 / (m * a) ≤ d / 8) (wide : 48 / d ≤ x)
    (ns : σ ∈ Icc 0 ν) (small : ν ≤ 1) (se : σ ≤ η) (nz : ζ ∈ Icc 0 η)
    (nq : 0 ≤ q) (pp : 0 < p) (height : p * x ^ 6 ≤ H)
    (fee : 2 * H * (d * C + 1) * ν ≤ θ / (m * a))
    (nh : η ≤ θ) (fees : highFactor S H * η ≤ θ)
    (labels : labelFactor H (13 * C + 1) 0 0 * η ≤ θ)
    (run : RunBudget f R p q S σ η) (sep : 2 * (q * (1 / x ^ 6)) < p)
    (flow : ∀ j, (∫⁻ u, lineFlux ((axis j).sectionVelocity
      (capVelocity P.pinwheelCompletion δ)) u) ≤ ENNReal.ofReal (x ^ 24)) :
    let w := x ^ 12 / (m * a)
    (∀ j, longFloor p q x w S η ζ ≤ longDifference f R j p q w ∧
      restartFloor p q x w S η ζ ≤ restartDifference f R j p q w) →
    WasteControl f R p q S σ (d * x ^ 12) (C * x ^ 24)
      (ν ^ 3 * (d * x ^ 12 * (C * x ^ 24)) / 14) (33 * θ * x ^ 18) := by
  intro w lower
  have px := zero_lt_one.trans_le hx
  have pw : 0 < w := by unfold w; positivity
  have nt := pn.le.trans nh
  have nv := ns.1.trans ns.2
  have energy : L ^ (3 / 5 : ℝ) = x ^ 18 := by rw [scale]; exact (root_laws hl).2.1
  refine ⟨η,w,ζ,ζ,θ,run,ns.1,nt,by positivity,sep,pw,?_,lower,flow,?_,?_,?_,?_⟩
  · have bound := (div_le_iff₀ pd).mp (wide.trans (le_self_pow₀ hx (by decide : 10 ≠ 0)))
    unfold w
    rw [div_eq_mul_one_div]
    linarith only [mul_le_mul_of_nonneg_right bound (sq_nonneg x),
      mul_le_mul_of_nonneg_right step (pow_nonneg px.le 12),one_le_pow₀ (n := 2) hx]
  · rw [energy]
    exact tube_oscillation px pd pc ns small nq sep height fee
  · rw [energy]
    apply (mesh_scaled hx pn one big ps ⟨pn.le,le_rfl⟩ nz nz pw nq sep height).trans
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right fees (pow_nonneg px.le 18))) _
  · rw [energy,show 13 * (C * x ^ 24) + x ^ 24 = (13 * C + 1) * x ^ 24 by ring]
    have bound := labels_scaled (V := 0) (M := 0) (W := 0) hx pn big
      ⟨ns.1,se⟩ (by positivity : 0 ≤ 13 * C + 1) le_rfl le_rfl pp.le height le_rfl (by simp)
    rw [mul_zero] at bound
    exact bound.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right labels (pow_nonneg px.le 18)))
  rw [energy]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg px.le 18)
  linarith only [se,nh,mul_le_mul_of_nonneg_right (se.trans one) nt]

end TraceGrid

end SquarePacking.WastedSpace.SharpWaste.Gap
