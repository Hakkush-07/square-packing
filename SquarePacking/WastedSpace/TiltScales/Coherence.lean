module

public import SquarePacking.WastedSpace.TiltScales.Sections
public import SquarePacking.WastedSpace.Chords.Moment
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Control of the centre phases at the secant frequency
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.TiltScales

open Chords

variable {n : ℕ} {L a : ℝ} (P : Packing (Fin n) L L)

def error (a : ℝ) (p : Point) :=
  discrepancy P a .vertical p + discrepancy P a .horizontal p.swap

theorem error_nn (a : ℝ) (p : Point) : 0 ≤ error P a p :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem error_integrable (hl : 0 ≤ L) (a : ℝ) :
    IntegrableOn (error P a) (rect L L) := by
  have fin : volume (rect L L) < ⊤ := by
    rw [Packing.volume_rect hl]; exact ENNReal.ofReal_lt_top
  have m : Measurable (error P a) := (discrepancy_meas P hl a .vertical).add
    ((discrepancy_meas P hl a .horizontal).comp measurable_swap)
  apply IntegrableOn.of_bound fin m.aestronglyMeasurable 4
  refine ae_of_all _ fun p => ?_
  rw [Real.norm_of_nonneg (error_nn P a p),error]
  linarith only [discrepancy_le P a .vertical p,discrepancy_le P a .horizontal p.swap]

theorem error_bound :
    ∃ C > (0 : ℝ), ∃ η > (0 : ℝ), ∀ {n : ℕ} {L a : ℝ} (P : Packing (Fin n) L L),
      0 ≤ L → 0 ≤ a → a ≤ η → (∀ i, a ≤ (P.tile i).inclination) →
      (∀ i, (P.tile i).inclination ≤ η) →
      (∫ p in rect L L, error P a p) ≤ C * L * (P.waste + otherEnergy P a) := by
  obtain ⟨C,hC,η,hη,est⟩ := section_estimate
  refine ⟨2*C,by positivity,η,hη,?_⟩
  intro n L a P hl ha le least cap
  let T := P.waste + otherEnergy P a
  have nn : 0 ≤ T := add_nonneg (P.waste_nonneg hl hl) (other_nonneg ..)
  have sec (d : TransportDirection) :
      (∫⁻ y in Icc (0:ℝ) L, ∫⁻ x in Icc (0:ℝ) L,
        ENNReal.ofReal (discrepancy P a d (x,y))) ≤ ENNReal.ofReal (C*T*L) := by
    apply (setLIntegral_mono' measurableSet_Icc (est P hl ha le least cap d)).trans_eq
    rw [setLIntegral_const,Real.volume_Icc,sub_zero,
      ENNReal.ofReal_mul (by positivity : 0 ≤ C*T)]
  have pos : 0 ≤ 2*C*L*T := by positivity
  apply (ENNReal.ofReal_le_ofReal_iff pos).mp
  rw [ofReal_integral_eq_lintegral_ofReal (error_integrable P hl a)
    (ae_of_all _ (error_nn P a))]
  have e (p) : ENNReal.ofReal (error P a p) =
      ENNReal.ofReal (discrepancy P a .vertical p) +
      ENNReal.ofReal (discrepancy P a .horizontal p.swap) :=
    ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
  simp_rw [e]
  have m := (discrepancy_meas P hl a .vertical).ennreal_ofReal
  have m' : Measurable (fun p : Point => ENNReal.ofReal (discrepancy P a .horizontal p.swap)) :=
    ((discrepancy_meas P hl a .horizontal).comp measurable_swap).ennreal_ofReal
  rw [lintegral_add_left m,rect,Measure.volume_eq_prod,
    setLIntegral_prod_symm _ m.aemeasurable,setLIntegral_prod _ m'.aemeasurable]
  apply (add_le_add (sec .vertical) (sec .horizontal)).trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

private theorem sum_offset {q : UnitSquare} {p : Point} (m : p ∈ q.openTile) :
    |p.1 + p.2 - (q.center.1 + q.center.2)| ≤ 2 := by
  have h := q.closedTile_subset_disk (q.openTile_subset_closedTile m)
  rw [show p ∈ disk q.center 1 ↔ dist (Complex.measurableEquivRealProd.symm p)
    (Complex.measurableEquivRealProd.symm q.center) < 1 from Iff.rfl,dist_eq_norm] at h
  have x : |p.1 - q.center.1| ≤ 1 := (Complex.abs_re_le_norm _).trans h.le
  have y : |p.2 - q.center.2| ≤ 1 := (Complex.abs_im_le_norm _).trans h.le
  rw [show p.1+p.2-(q.center.1+q.center.2) = (p.1-q.center.1)+(p.2-q.center.2) by ring]
  exact (abs_add_le ..).trans (by linarith)

private theorem wave_offset {q : UnitSquare} {p : Point} (m : p ∈ q.openTile)
    (ha : 0 ≤ a) (le : a ≤ 1 / 1024) :
    ‖wave (Real.cos a) q.center * gridPhase (rate a * (p.1+p.2)) -
      gridPhase (q.center.1+q.center.2)‖ ≤ 16*a := by
  have r := rate_bounds (show |a| ≤ 1/1024 by rwa [abs_of_nonneg ha])
  have u : |rate a| ≤ a := by rw [abs_of_nonpos r.2]; nlinarith
  rw [wave,← gridPhase_add]
  apply (norm_gridPhase_sub_le ..).trans
  rw [show (q.center.1+q.center.2) / Real.cos a + rate a * (p.1+p.2) -
      (q.center.1+q.center.2) = rate a * (p.1+p.2-(q.center.1+q.center.2)) by
    unfold rate;ring,abs_mul]
  have h := mul_le_mul u (sum_offset m) (abs_nonneg _) ha
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*Real.pi),
    mul_le_mul_of_nonneg_right Real.pi_lt_four.le ha]

theorem centre_error (hl : 0 ≤ L) {i : Fin n} {p : Point} (m : p ∈ (P.tile i).openTile)
    (ha : 0 ≤ a) (le : a ≤ (P.tile i).inclination) (sm : (P.tile i).inclination ≤ 1 / 1024) :
    ‖wave (Real.cos a) (P.tile i).center - 1‖ ≤ 32 * (P.tile i).inclination + error P a p := by
  let q := P.tile i
  have point (d : TransportDirection) :
      ‖d.component (P.centerPhase p) - gridPhase (rate a * (d.physical.symm p).2)‖ ≤
        8*q.inclination + discrepancy P a d (d.physical.symm p) := by
    have h := d.centerPhase_error_of_completion P (P.realCompletion hl hl) m
      (sm.trans (by unfold slopeCutoffAngle;linarith [Real.pi_gt_three]))
    apply (norm_sub_le_norm_sub_add_norm_sub _ (d.phase P.pinwheelCompletion
      (d.physical.symm p)) _).trans
    exact add_le_add (h.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four])
      q.inclination_nonneg)) le_rfl
  simp only [P.centerPhase_of_mem m] at point
  let x := gridPhase (q.center.1-1/2)
  let y := gridPhase (q.center.2-1/2)
  let u := gridPhase (rate a*p.1)
  let v := gridPhase (rate a*p.2)
  have hx : ‖x-u‖ ≤ 8*q.inclination + discrepancy P a .horizontal p.swap := point .horizontal
  have hy : ‖y-v‖ ≤ 8*q.inclination + discrepancy P a .vertical p := point .vertical
  have comp : ‖gridPhase (q.center.1+q.center.2) - gridPhase (rate a * (p.1+p.2))‖ ≤
      16*q.inclination + error P a p := by
    rw [show gridPhase (q.center.1+q.center.2) = x*y by
          dsimp [x,y]
          rw [← gridPhase_add,show q.center.1-1/2+(q.center.2-1/2) =
            q.center.1+q.center.2-1 by ring,gridPhase_sub_one],
        mul_add,gridPhase_add]
    change ‖x*y-u*v‖ ≤ _
    rw [show x*y-u*v = (x-u)*y + u*(y-v) by ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul,show ‖y‖ = 1 from norm_gridPhase _,
      show ‖u‖ = 1 from norm_gridPhase _,mul_one,one_mul]
    unfold error
    linarith only [hx,hy]
  have h := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (wave_offset m ha (le.trans sm)) comp)
  rw [← sub_one_mul,norm_mul,norm_gridPhase,mul_one] at h
  unfold q at h
  linarith only [le,h]

end SquarePacking.WastedSpace.TiltScales
