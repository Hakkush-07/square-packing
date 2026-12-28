module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Velocity
public import SquarePacking.WastedSpace.SharpWaste.Charging.Trims
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing the derivative test before the allocation tolerances
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

/-- Physical velocity derivative in section coordinates. Choosing the
horizontal direction corresponds to differentiation with respect to x. -/
def velocityMass {ι : Type} (tile : ι → UnitSquare) (g : UnitSquare → ℝ)
    (d : TransportDirection) (Z : Set Point) :=
  ∫⁻ p in Z, ENNReal.ofReal
    |fderiv ℝ (smoothComponent tile g) (d.physical p) (d.physical (0, 1))|

theorem normal_comparison :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L δ : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
    0 < δ → δ ≤ Real.pi / 8 → ∀ (g : UnitSquare → ℝ) (d : TransportDirection) (Z : Set Point),
    MeasurableSet Z →
    (∀ p ∈ Z, ∀ i, (disk (d.physical p) 1 ∩ (P.pinwheelCompletion i).openTile).Nonempty →
      g (P.pinwheelCompletion i) = Real.tan (signedCap δ (P.pinwheelCompletion i))) →
    velocityMass P.pinwheelCompletion g d Z ≤ normalMass P.pinwheelCompletion δ d Z +
      ENNReal.ofReal (δ ^ 2 * C * ((diskArea 10).toReal * P.waste)) := by
  obtain ⟨C,pc,rate⟩ := velocity_rate
  refine ⟨C,pc,?_⟩
  intro n L δ P hl hp hs g d Z mz near
  let q := P.pinwheelCompletion
  have hd := P.pinwheelCompletion_disjoint hl hl
  have vol := P.volume_pinwheelCompletion_uncovered hl
  have fin := vol.trans_ne ENNReal.ofReal_ne_top
  let f := fun p => δ ^ 2 * C * wasteAt q (d.physical p)
  have ig : Integrable f :=
    ((physical_volume d).integrable_comp_of_integrable (integral_wasteAt q fin).1).const_mul _
  have m : Measurable (fun p => ENNReal.ofReal (f p)) :=
    (measurable_const.mul ((measurable_wasteAt q).comp
      d.physical.continuous.measurable)).ennreal_ofReal
  have cost : (∫⁻ p, ENNReal.ofReal (f p)) =
      ENNReal.ofReal (δ ^ 2 * C * ((diskArea 10).toReal * P.waste)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ig (ae_of_all _ fun p =>
      mul_nonneg (by positivity) (wasteAt_nonneg ..))]
    unfold f
    rw [integral_const_mul,integral_physical,(integral_wasteAt q fin).2,
      vol,ENNReal.toReal_ofReal (P.waste_nonneg hl hl)]
  rw [← cost]
  refine le_trans ?_ (add_le_add (le_refl _) (setLIntegral_le_lintegral Z _))
  rw [normalMass,← lintegral_add_right _ m]
  apply setLIntegral_mono' mz
  intro p h
  simp only [sectionAngle_rate hd hp]
  exact (ENNReal.ofReal_le_ofReal (rate q hd hp hs g _ _ (by
    rw [d.physical.norm_map,Prod.norm_mk]
    norm_num) (near p h))).trans ENNReal.ofReal_add_le

/-- Make the test width independent of the trim parameter of the main
allocation. This avoids dividing an unspecified vanishing slack by
another quantity that tends to zero. -/
theorem test_width {A M C ε : ℝ} (pa : 0 < A) (pm : 0 < M) (pc : 0 < C) (pe : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ 32 * ρ ≤ 1 ∧
    ∀ {η δ : ℝ}, 0 < η → 384 * η ≤ ρ → 0 < δ → δ ≤ ρ * η →
      (localLoss A M 0 ρ η δ + δ ^ 2 * C) * (diskArea 10).toReal ≤ ε / 2 := by
  let B := priceSlope A M C
  have nb : 0 ≤ B := by
    have := patchCount_nn
    unfold B priceSlope
    positivity
  let ρ := min (1 / 32) (ε / (1 + B))
  have pr : 0 < ρ := by unfold ρ; positivity
  have sr : 32 * ρ ≤ 1 := by linarith [show ρ ≤ 1 / 32 from min_le_left ..]
  refine ⟨ρ,pr,sr,?_⟩
  intro η δ ph sh pd sd
  have acc : Accuracy 1 ρ η 0 :=
    ⟨zero_lt_one,le_rfl,pr,sr,ph,by linarith,le_rfl,by norm_num⟩
  have small : δ ≤ 1 := by
    have := mul_le_of_le_one_right pr.le (show η ≤ 1 by linarith)
    linarith
  have b : localLoss A M 0 ρ η δ + δ ^ 2 * C ≤ localLoss A M C ρ η δ := by
    unfold localLoss
    linarith only [mul_le_mul_of_nonneg_right (show δ ^ 2 ≤ 2 * δ by nlinarith) pc.le]
  have bound := trim_error pa pm pc acc sd
  have cut := (le_div_iff₀ (by positivity : 0 < 1 + B)).mp
    (show ρ ≤ ε / (1 + B) from min_le_right ..)
  unfold Charging.excess at bound
  unfold B at cut
  linarith only [bound,cut,pr,mul_le_mul_of_nonneg_right b
    (ENNReal.toReal_nonneg (a := diskArea 10))]

end SquarePacking.WastedSpace.SharpWaste.Gap
