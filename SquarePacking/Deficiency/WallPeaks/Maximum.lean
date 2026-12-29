module

public import SquarePacking.Deficiency.WallPeaks.High
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The peak bound before subtracting the floor

An excursion starting and ending below the cutoff pays for its
rise and fall. Remove the floor separately, once per entering cell. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallPeaks

open WastedSpace.SharpWaste

open Spans Charging PhysicalWindows

variable {n : ℕ} {L l r δ W U Y e α β K J A ρ ξ D b γ η : ℝ}
    {P : Packing (Fin n) L L} {dir : TransportDirection}
    {F : TransverseFlow (dir.sectionVelocity (capVelocity P.pinwheelCompletion δ)) l}
    {I : Finset ℤ} {Q : ↥I → Tube P.pinwheelCompletion δ} {R : ↥I → Work}
    {cost : ℝ → ℝ} {y t h p u μ : ℝ} {S B : Set ℝ}

def majorant {ι : Type} {tile : ι → UnitSquare} {v : Point → ℝ}
    (Q : ↥I → Tube tile δ) (R : ↥I → Work) (F : TransverseFlow v l)
    (W μ y t h z : ℝ) :=
  μ + cellValue W (fun i _ => peakAdd (Q i) (R i) μ y t) (partner F y h z)

theorem majorant_bound (grid : Grid F r W U Y e α β K J A ρ ξ D b γ I Q)
    (hl : 0 ≤ L) (pw : 0 < W) (sg : γ ≤ 1 / 10) (nf : 0 ≤ ξ)
    (budget : EntryBudget P.pinwheelCompletion δ dir F r cost)
    (hv : ContDiff ℝ 1 (dir.sectionVelocity (capVelocity P.pinwheelCompletion δ)))
    (hy : y ∈ Icc l r) (ms : MeasurableSet S) (mb : MeasurableSet B)
    (safe : ∀ z ∈ S, Safe F cost y p u (p * u) (z + h))
    (follow : ∀ z ∈ S, ∃ i, ∀ x, move F y x (z + h) ∈ strip (Q i) x)
    (inside : ∀ z ∈ S, partner F y h z ∈ B) (R : ↥I → Work) (μ t : ℝ) :
    (∫⁻ z in S, ENNReal.ofReal (majorant Q R F W μ y t h z)) ≤
      ENNReal.ofReal μ * volume S + ENNReal.ofReal (1 + u) *
        (ENNReal.ofReal (1 / 2) * high Q R W μ y t B +
          ENNReal.ofReal (2 * ξ * ((diskArea 200).toReal * P.waste))) := by
  let v := cellValue W (fun i _ => peakVariation (Q i) (R i) μ y t)
  let f := cellValue W (fun i _ => (Q i).floor / (Q i).M)
  let q := fun a => ENNReal.ofReal (1 / 2) * B.indicator v a + ENNReal.ofReal (f a)
  have mv : Measurable v := cell_measurable fun _ => measurable_const
  have total : (∫⁻ a, q a) ≤ ENNReal.ofReal (1 / 2) * high Q R W μ y t B +
      ENNReal.ofReal (2 * ξ * ((diskArea 200).toReal * P.waste)) := by
    unfold q
    rw [lintegral_add_left (show Measurable (fun a => ENNReal.ofReal (1 / 2) * B.indicator v a)
      from measurable_const.mul (mv.indicator mb)),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_indicator mb]
    exact add_le_add le_rfl (floor_bound grid hl pw sg nf)
  have k := (partner_bound budget hv hy ms safe q).trans (mul_le_mul_right total _)
  apply le_trans _ (add_le_add le_rfl k)
  rw [← setLIntegral_const,← lintegral_add_left measurable_const]
  apply setLIntegral_mono' ms
  intro z hz
  obtain ⟨i,hi⟩ := partner_cell grid (follow z hz)
  dsimp only [q,majorant,v,f]
  rw [indicator_of_mem (inside z hz),cell_eval pw _ hi,cell_eval pw _ hi,cell_eval pw _ hi]
  apply (ENNReal.ofReal_add_le ..).trans
  apply add_le_add le_rfl
  unfold peakAdd
  apply (ENNReal.ofReal_add_le ..).trans
  apply add_le_add _ le_rfl
  rw [div_eq_inv_mul,← one_div, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1 / 2)]
  exact mul_le_mul_right ENNReal.ofReal_toReal_le _

end SquarePacking.Deficiency.WallPeaks
