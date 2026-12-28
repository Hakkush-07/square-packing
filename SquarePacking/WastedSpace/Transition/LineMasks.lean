module

public import SquarePacking.WastedSpace.Transition.LineEnergy
public import SquarePacking.WastedSpace.Transition.PhysicalLines
import Mathlib.Tactic.Linarith

/-! # Joint construction of the two masks -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste

variable {k n : ℕ} {r : ℝ}

def profile (P : Packing (Fin n) (k + r) (k + r)) (d : TransportDirection) (t s : ℝ) :=
  sectionLoss (gridPhaseRate d P.pinwheelCompletion t) s (k + r)

/-- Fraction of transverse coordinates on which the integral of the
actual squared inclination is at least one. -/
def fraction {L : ℝ} (P : Packing (Fin n) L L) (d : TransportDirection) :=
  1 - volume.real (lowLines P d) / L

theorem fraction_bounds {L : ℝ} (P : Packing (Fin n) L L) (d : TransportDirection)
    (hl : 0 < L) :
    fraction P d ∈ Icc (0 : ℝ) 1 ∧ L * (1 - fraction P d) = volume.real (lowLines P d) := by
  have ub : volume.real (lowLines P d) ≤ L := by
    apply (measureReal_mono (μ := volume)
      (show lowLines P d ⊆ Icc 0 L from fun _ h => h.1) measure_Icc_lt_top.ne).trans
    rw [Real.volume_real_Icc, sub_zero, max_eq_left hl.le]
  unfold fraction
  refine ⟨⟨sub_nonneg.mpr ((div_le_one hl).mpr ub),
    sub_le_self _ (div_nonneg measureReal_nonneg hl.le)⟩, ?_⟩
  rw [sub_sub_cancel, mul_div_cancel₀ _ hl.ne']

/-- The masses and angular energy refer to exactly the same pair of
masks. The start of the phase prediction can differ by direction. -/
theorem line_masks :
    ∃ C D F δ : ℝ, 0 < C ∧ 0 < D ∧ 0 < F ∧ 0 < δ ∧
    ∀ {k n : ℕ} {r t w : ℝ}, 0 ≤ r → r ≤ 1 / 4 → 0 < t → t ≤ δ → 1 ≤ w →
    ∀ P : Packing (Fin n) (k + r) (k + r),
    let B := C * (P.waste / t + t * P.waste ^ 2)
    let V := D * (2 * w) * t * P.waste
    ∃ s < (0 : ℝ), ∃ u < (0 : ℝ),
    let J := profile P .horizontal t s
    let K := profile P .vertical t u
    (volume.real (lowLines P .horizontal) ≤ (∫ y in Icc 0 (k + r), mask J w y) + 4 * (B + V)) ∧
    (volume.real (lowLines P .vertical) ≤ (∫ x in Icc 0 (k + r), mask K w x) + 4 * (B + V)) ∧
    maskedEnergy P t (mask J w) (mask K w) ≤ 2 * (4 * B + F * t * P.waste) := by
  obtain ⟨C,D,δ,hc,hd,hδ,choose⟩ := phase_bound
  obtain ⟨F,hf,energy⟩ := energy_of_lines
  obtain ⟨H,ph,width⟩ := physical_width
  refine ⟨4 * C + 3 * H,D,F,min δ (1/2),by positivity,hd,hf,by positivity,?_⟩
  intro k n r t w hr hu ht hv hw P B V
  let L := (k : ℝ) + r
  let f := gridPhaseSpeed P.pinwheelCompletion t
  have hl : 0 ≤ L := by unfold L; positivity
  have nn := P.waste_nonneg hl hl
  have nb : 0 ≤ B := by unfold B; positivity
  have nv : 0 ≤ V := by unfold V; positivity
  have dis := P.pinwheelCompletion_disjoint hl hl
  have cf : Continuous f := (contDiff_gridPhaseSpeed _ dis ht.le).continuous
  have pw : 0 < w := by linarith
  let U := P.waste / t + t * P.waste ^ 2
  have nu : 0 ≤ U := by unfold U; positivity
  have h₁ : t ≤ 1 / 2 := (le_min_iff.mp hv).2
  have tw : t * P.waste ≤ U := by
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [le_div_iff₀ ht]
    linarith only [mul_le_mul_of_nonneg_right (show t ^ 2 ≤ 1 by nlinarith) nn]
  have b : C * U ≤ B := by
    change C * U ≤ (4 * C + 3 * H)*U
    exact mul_le_mul_of_nonneg_right (by linarith) nu
  have one (d : TransportDirection) : ∃ s < (0 : ℝ),
      let J := profile P d t s
      Continuous J ∧
      (volume.real (lowLines P d) ≤ (∫ x in Icc 0 L, mask J w x) + 4 * (B + V)) ∧
      (∫⁻ z, lineCost d f J L z) ≤ 2 * ENNReal.ofReal B := by
    obtain ⟨s,hs,loss,var⟩ := choose hr ht (le_min_iff.mp hv).1 P d
    have hq : ContDiff ℝ 1 (gridPhaseRate d P.pinwheelCompletion t) :=
      (contDiff_gridPhaseRate d _ dis ht.le).of_le (by simp)
    have hj := continuous_loss hq (hs.le.trans hl)
    have small : 0 ≤ C * U := by positivity
    have raw := width P d hl hu ht h₁ hs small loss
    have mass := mask_mass hq (hs.le.trans hl) pw hu small nv loss (var _ (by positivity))
    refine ⟨s,hs,hj,?_,lineCost_le d cf (fun z => (gridPhaseSpeed_mem _ dis ht.le z).1)
      hs.le hl hu hj (loss.trans (ENNReal.ofReal_le_ofReal b))⟩
    apply raw.trans
    apply (add_le_add mass le_rfl).trans
    rw [add_assoc]
    apply add_le_add le_rfl
    change _ ≤ 4 * ((4 * C + 3 * H) * U + V)
    linarith only [mul_le_mul_of_nonneg_left tw ph.le]
  obtain ⟨s,hs,hj,mj,h⟩ := one .horizontal
  obtain ⟨u,us,hk,mk,v⟩ := one .vertical
  exact ⟨s,hs,u,us,mj,mk,energy hr ht (le_min_iff.mp hv).2 hw nb P hj hk h v⟩

end SquarePacking.WastedSpace.Transition
