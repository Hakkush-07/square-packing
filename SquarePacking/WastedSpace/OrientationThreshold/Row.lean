module

public import SquarePacking.WastedSpace.OrientationThreshold.Balance
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Transverse error at a row boundary
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.OrientationThreshold

def upperRow (q : UnitSquare) : Table := fun _ y => if row q < y then 1 else 0

theorem upperRow_le (q : UnitSquare) (x y : ℤ) : |upperRow q x y| ≤ 1 := by
  unfold upperRow
  split <;> simp

def cross (q : UnitSquare) := ∫ p in q.closedTile, sample (upperRow q) p

private def window (a x : ℝ) := (Icc a (a+1 / 100)).indicator (fun _ => (1:ℝ)) (Int.fract x)

private theorem window_mass {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 92 / 100) (x : ℝ) :
    (∫ t in Icc (x-1 / 2) (x+1 / 2), window a t) = 1 / 100 := by
  have per : Function.Periodic (window a) 1 := by
    intro t
    simp [window]
  rw [show x+1 / 2 = x-1 / 2+1 by ring,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),per.intervalIntegral_add_eq _ 0,zero_add,
    intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    setIntegral_congr_set Ico_ae_eq_Icc.symm]
  have e : EqOn (window a) ((Icc a (a+1 / 100)).indicator (fun _ => (1:ℝ))) (Ico 0 1) := by
    intro z h
    simp only [window,Int.fract_eq_self.mpr h]
  have sub : Icc a (a+1 / 100) ⊆ Ico 0 1 :=
    fun _ h => ⟨ha.trans h.1,by linarith [h.2]⟩
  rw [setIntegral_congr_fun measurableSet_Ico e,setIntegral_indicator measurableSet_Icc,
    inter_eq_self_of_subset_right sub,setIntegral_const,smul_eq_mul,mul_one,measureReal_def,
    Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
  ring

private def box (q : UnitSquare) (t : ℝ) : Set Point :=
  Icc (q.center.1-t) (q.center.1+t) ×ˢ Icc (q.center.2-t) (q.center.2+t)

private theorem aligned (q : UnitSquare) :
    (∫ p in box q (1 / 2), sample (upperRow q) p) = 0 := by
  let g (y : ℝ) := (if row q < ⌊y⌋ then (1:ℝ) else 0) *
    (Icc (7 / 100:ℝ) (8 / 100)).indicator (fun _ => (1:ℝ)) (Int.fract y)
  have e : sample (upperRow q) = fun p : Point =>
      (window (7 / 100) p.1 - window (92 / 100) p.1) * g p.2 := by
    funext p
    have fact (a : ℝ) : probe a p = window a p.1 *
        (Icc (7 / 100:ℝ) (8 / 100)).indicator (fun _ => (1:ℝ)) (Int.fract p.2) := by
      by_cases y : Int.fract p.2 ∈ Icc (7 / 100:ℝ) (8 / 100) <;>
        simp only [probe,window,indicator,mem_prod,y,and_true,and_false,ite_false,
          ite_true,mul_one,mul_zero]
    simp only [sample,left,right,fact,g,upperRow]
    ring
  have int (a : ℝ) : IntegrableOn (window a) (Icc (q.center.1-1 / 2) (q.center.1+1 / 2)) := by
    have m : Measurable (window a) :=
      (measurable_const.indicator measurableSet_Icc).comp measurable_fract
    apply IntegrableOn.of_bound (by simp) m.aestronglyMeasurable 1
    apply ae_of_all
    intro x
    simp only [window,indicator]
    split <;> simp
  rw [e,box,Measure.volume_eq_prod,
    setIntegral_prod_mul (fun x => window (7 / 100) x - window (92 / 100) x) g,
    integral_sub (int _) (int _),
    window_mass (by norm_num) (by norm_num),window_mass (by norm_num) (by norm_num),
    sub_self,zero_mul]

private theorem common {q : UnitSquare} {p : Point} (small : q.inclination ≤ 1 / 1000)
    (m : p ∈ box q (1 / 2 - q.inclination)) : p ∈ q.closedTile := by
  have ha := q.inclination_nonneg
  have prod {x y z t : ℝ} (h : z ∈ Icc (x-(1 / 2 - q.inclination)) (x+(1 / 2 - q.inclination)))
      (h' : |y| ≤ t) :
      -((1 / 2 - q.inclination)*t) ≤ (z-x)*y ∧ (z-x)*y ≤ (1 / 2 - q.inclination)*t :=
    abs_le.mp (by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩) h'
        (abs_nonneg _) (by linarith))
  have hs : |Real.sin q.canonical.angle| ≤ q.inclination :=
    Real.abs_sin_le_abs.trans_eq q.abs_signedAngle
  have hc := Real.abs_cos_le_one q.canonical.angle
  have a := prod m.1 hs
  have b := prod m.2 hs
  have c := prod m.1 hc
  have d := prod m.2 hc
  rw [← q.closedTile_canonical]
  simp only [UnitSquare.closedTile,mem_preimage,mem_prod]
  simp only [UnitSquare.coord,UnitSquare.canonical,mem_Icc,neg_mul] at a b c d ⊢
  constructor <;> constructor <;> linarith [sq_nonneg q.inclination]

private theorem box_volume (q : UnitSquare) {t : ℝ} (ht : 0 ≤ t) :
    volume (box q t) = ENNReal.ofReal ((2*t)^2) := by
  rw [box,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

theorem cross_le {q : UnitSquare} (small : q.inclination ≤ 1 / 1000) :
    |cross q| ≤ 8*q.inclination := by
  let U := box q (1 / 2 - q.inclination)
  have hn := q.inclination_nonneg
  have diff (V : Set Point) (sub : U ⊆ V) (vol : volume V = 1) :
      |(∫ p in V, sample (upperRow q) p) - ∫ p in U, sample (upperRow q) p| ≤
        4*q.inclination := by
    have fin := vol.trans_lt ENNReal.one_lt_top
    have m : MeasurableSet U := measurableSet_Icc.prod measurableSet_Icc
    rw [← setIntegral_sdiff m (int_sample fin (upperRow_le q)) sub,← Real.norm_eq_abs]
    apply (norm_setIntegral_le_of_norm_le_const_ae
      (lt_of_le_of_lt (measure_mono sdiff_subset) fin)
      (ae_of_all _ fun _ => abs_sample (upperRow_le q) _)).trans
    rw [one_mul,measureReal_sdiff sub m fin.ne,measureReal_def,measureReal_def,vol,
      ENNReal.toReal_one,box_volume q (show 0 ≤ 1 / 2 - q.inclination by linarith),
      ENNReal.toReal_ofReal (sq_nonneg _)]
    linarith [sq_nonneg q.inclination]
  have a := diff q.closedTile (fun _ h => common small h) q.volume_closedTile
  have b := diff (box q (1 / 2)) (prod_mono (Icc_subset_Icc (by linarith) (by linarith))
    (Icc_subset_Icc (by linarith) (by linarith))) (by rw [box_volume q (by norm_num)];norm_num)
  rw [aligned] at b
  rw [cross,abs_le]
  constructor <;> linarith [abs_le.mp a,abs_le.mp b]

end SquarePacking.WastedSpace.OrientationThreshold
