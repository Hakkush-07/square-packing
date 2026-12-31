module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Masks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A signed test on one restarted piece

The error has two parts. A change of the height mask multiplies
the current section mass. A change of the transverse aperture
multiplies the current mask and the comparison cap.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging
open scoped Interval

variable {velField : Point → ℝ} {reading : TransportDirection → Point → ℝ}
variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    {Q : Tube tile δ velField reading} {R : Work} {ν : Measure ℝ}
    {χ ψ g : ℝ → ℝ} {K : ℝ}

structure PieceData (Q : Tube tile δ velField reading) (R : Work) (K : ℝ) : Prop where
  order : Q.a ≤ Q.b
  flow : Continuous (Q.d.sectionVelocity velField)
  cont : Continuous (Q.value R)
  cap : ∀ t, trace Q R t ∈ Icc 0 K
  time : Icc R.first R.last ⊆ Ioo Q.l Q.r

theorem data_of_ready {Q : Tube tile δ} {ρ η κ B H : ℝ} (r : Q.Ready R ρ η κ B H)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (nk : 0 ≤ K)
    (eq : Q.transform = compareAt K Q.slope (Q.floor / Q.M)) : PieceData Q R K := by
  obtain ⟨_,_,flow⟩ := packing_flow
  refine ⟨r.order,(flow tile hd hp hs Q.d).1.continuous,r.continuous hd hp,?_,?_⟩
  · intro t
    unfold trace
    by_cases h : t ∈ Icc R.first R.last
    · rw [indicator_of_mem h,Tube.value_comparison eq]
      exact comparison_cap nk ..
    rw [indicator_of_notMem h]
    exact ⟨le_rfl,nk⟩
  intro t ht
  exact ⟨by linarith [ht.1,r.start],by linarith [ht.2,r.stop]⟩

def sectionSignal (Q : Tube tile δ velField reading) (R : Work) (t : ℝ) :=
  Q.width t * trace Q R t

def testWeight (Q : Tube tile δ velField reading) (χ ψ : ℝ → ℝ) (t : ℝ) :=
  aperture Q χ t * ψ t

def fee (Q : Tube tile δ velField reading) (R : Work) (χ ψ g : ℝ → ℝ) (K t s x : ℝ) :=
  sectionSignal Q R x * (∫ u in uIcc t s, g u) +
    K * ψ x * (∫ u in uIcc t s, rate Q R χ u)

def pay (Q : Tube tile δ velField reading) (R : Work) (χ ψ g : ℝ → ℝ) (K h x : ℝ) :=
  ENNReal.ofReal (sectionSignal Q R x) * sweep volume (fun u => ENNReal.ofReal (g u)) h x +
    ENNReal.ofReal (K * ψ x) * sweep volume (fun u => ENNReal.ofReal (rate Q R χ u)) h x

namespace PieceData

variable (p : PieceData Q R K)
include p

theorem signal_nn (t : ℝ) : 0 ≤ sectionSignal Q R t :=
  mul_nonneg (sub_nonneg.mpr ((Q.F.strictMono_position t).monotone p.order)) (p.cap t).1

theorem rate_m (c : Cut χ) : Measurable (rate Q R χ) :=
  (c.change_cont Q p.flow).abs.measurable.indicator measurableSet_Icc

theorem pay_m (c : Cut χ) (a : Mask ψ g) (mg : Measurable g) (h : ℝ) :
    Measurable (pay Q R χ ψ g K h) := by
  have mz : Measurable (sectionSignal Q R) :=
    ((Q.F.continuous_trajectory Q.b).sub (Q.F.continuous_trajectory Q.a)).measurable.mul
      (p.cont.measurable.indicator measurableSet_Icc)
  exact (mz.ennreal_ofReal.mul (sweep_measurable mg.ennreal_ofReal h)).add
    ((a.cont.measurable.const_mul K).ennreal_ofReal.mul
      (sweep_measurable (p.rate_m c).ennreal_ofReal h))

theorem convert_fee (c : Cut χ) (a : Mask ψ g) (t s : ℝ) :
    ENNReal.ofReal (fee Q R χ ψ g K t s t) = pay Q R χ ψ g K (s - t) t := by
  have kp : 0 ≤ K := (p.cap t).1.trans (p.cap t).2
  have n := p.signal_nn t
  have m := (a.range t).1
  have i : 0 ≤ ∫ u in uIcc t s, g u := integral_nonneg (fun y => a.nn y)
  have j : 0 ≤ ∫ u in uIcc t s, rate Q R χ u := integral_nonneg (fun y => rate_nn Q R χ y)
  have ir : Integrable (rate Q R χ) :=
    (c.change_cont Q p.flow).abs.integrableOn_Icc.integrable_indicator measurableSet_Icc
  unfold fee pay sweep
  rw [add_sub_cancel,ENNReal.ofReal_add (mul_nonneg n i) (mul_nonneg (mul_nonneg kp m) j),
    ENNReal.ofReal_mul n,ENNReal.ofReal_mul (mul_nonneg kp m),
    ofReal_integral_eq_lintegral_ofReal a.slope.integrableOn (ae_of_all _ a.nn),
    ofReal_integral_eq_lintegral_ofReal ir.integrableOn (ae_of_all _ (rate_nn Q R χ))]

theorem cost (c : Cut χ) (a : Mask ψ g) (t s : ℝ) (x : ℝ) (hx : x ∈ uIcc t s)
    (u : ℝ) (hu : u ∈ uIcc t s ∩ Icc R.first R.last) :
    (testWeight Q χ ψ x - testWeight Q χ ψ u) * trace Q R x ≤ fee Q R χ ψ g K t s x := by
  obtain ⟨nx,bx⟩ := p.cap x
  have k := nx.trans bx
  have i : 0 ≤ ∫ u in uIcc t s, g u := integral_nonneg (fun y => a.nn y)
  have j : 0 ≤ ∫ u in uIcc t s, rate Q R χ u := integral_nonneg (fun y => rate_nn Q R χ y)
  have n := p.signal_nn x
  have m := (a.range x).1
  by_cases tx : x ∈ Icc R.first R.last
  case neg =>
    have z : trace Q R x = 0 := indicator_of_notMem tx _
    rw [z,mul_zero,fee]
    positivity
  obtain ⟨na,wa⟩ := c.range_aperture p.order x
  have nu := (c.range_aperture p.order u).1
  have move := abs_le.mp (a.move hx hu.1)
  have width := abs_le.mp (c.aperture_change p.order p.flow tx hu.2 hx hu.1)
  have diff : testWeight Q χ ψ x - testWeight Q χ ψ u ≤
      Q.width x * (∫ v in uIcc t s, g v) + ψ x * (∫ v in uIcc t s, rate Q R χ v) := by
    unfold testWeight
    rcases le_total (ψ u) (ψ x) with lo | lo
    · linarith only [mul_le_mul_of_nonneg_left move.2 na,
        mul_le_mul_of_nonneg_right wa i, mul_le_mul_of_nonneg_left width.2 (a.range u).1,
        mul_le_mul_of_nonneg_right lo j]
    linarith only [mul_le_mul_of_nonneg_left lo nu,mul_le_mul_of_nonneg_left width.2 m,
      mul_nonneg (na.trans wa) i]
  unfold fee sectionSignal
  linarith only [mul_le_mul_of_nonneg_right diff nx,
    mul_le_mul_of_nonneg_right bx (mul_nonneg m j)]

end PieceData

end SquarePacking.WastedSpace.SharpWaste.Spans
