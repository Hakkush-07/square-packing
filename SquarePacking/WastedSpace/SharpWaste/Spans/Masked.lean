module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Piece
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An integrated test on a single piece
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

def weightedCost (Q : Tube tile δ velField reading) (R : Work) (ν : Measure ℝ) (χ ψ : ℝ → ℝ) :=
  ∫⁻ t, ENNReal.ofReal (testWeight Q χ ψ t) ∂Q.withEnds R ν

def error (Q : Tube tile δ velField reading) (R : Work) (χ ψ g : ℝ → ℝ) (K h : ℝ) :=
  (∫⁻ t, pay Q R χ ψ g K h t) + ∫⁻ t, pay Q R χ ψ g K (-h) t

theorem finite_ends (law : TimeMeasure (Q.value R) R.first R.last ν)
    (lr : R.first ≤ R.last) (mp : 0 < Q.M) (fin : Q.total R ≠ ∞) :
    IsFiniteMeasure (Q.withEnds R ν) := by
  have fv : eVariationOn (Q.value R) (Icc R.first R.last) ≠ ∞ := by
    intro eq
    exact fin (by rw [Tube.total,variation,eq,ENNReal.mul_top (ENNReal.ofReal_pos.mpr mp).ne'])
  constructor
  simp only [Tube.withEnds,add_apply,smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    law _ _ le_rfl lr le_rfl,measure_univ, mul_one]
  exact ENNReal.add_lt_top.mpr ⟨fv.lt_top,
    ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩⟩

theorem PieceData.masked (p : PieceData Q R K) (c : Cut χ) (a : Mask ψ g)
    (mg : Measurable g) (law : TimeMeasure (Q.value R) R.first R.last ν)
    [SFinite (Q.withEnds R ν)] (h : ℝ) :
    gain Q R (testWeight Q χ ψ) h ≤
      ENNReal.ofReal |h| * weightedCost Q R ν χ ψ + error Q R χ ψ g K h := by
  have pos (t) : 0 ≤ testWeight Q χ ψ t :=
    mul_nonneg (c.range_aperture p.order t).1 (a.range t).1
  have kp : 0 ≤ K := (p.cap 0).1.trans (p.cap 0).2
  apply signed_shift law p.cont (fun t => (p.cap t).1) ((c.continuous p.order).mul a.cont)
    pos (p.pay_m c a mg) (fee := fee Q R χ ψ g K) _ (p.cost c a)
  · intro t s
    refine ⟨(p.convert_fee c a t s).le,?_⟩
    rw [← p.convert_fee c a s t,fee,fee,uIcc_comm]
  intro t s x
  exact add_nonneg (mul_nonneg (p.signal_nn _) (integral_nonneg fun _ => a.nn _))
    (mul_nonneg (mul_nonneg kp (a.range x).1) (integral_nonneg fun _ => rate_nn ..))

def zone (d : TransportDirection) (I : Set ℝ) :=
  {p : Point | (d.physical.symm p).1 ∈ I}

theorem zone_measurable (d : TransportDirection) {I : Set ℝ} (m : MeasurableSet I) :
    MeasurableSet (zone d I) :=
  m.preimage (measurable_fst.comp d.physical.symm.continuous.measurable)

theorem physical_strip (Q : Tube tile δ velField reading) (R : Work) (ν : Measure ℝ) {I : Set ℝ}
    (m : MeasurableSet I) :
    Q.physicalMass R ν (zone Q.d I) = ∫⁻ t,
      volume (I ∩ Ioo (Q.F.position t Q.a) (Q.F.position t Q.b)) ∂Q.withEnds R ν := by
  have ms : MeasurableSet Q.strip :=
    (measurableSet_lt ((Q.F.continuous_trajectory Q.a).measurable.comp measurable_fst)
      measurable_snd).inter (measurableSet_lt measurable_snd
        ((Q.F.continuous_trajectory Q.b).measurable.comp measurable_fst))
  have mm : Measurable (fun p : Point => Q.d.physical p.swap) :=
    Q.d.physical.continuous.measurable.comp measurable_swap
  have mz := (zone_measurable Q.d m).preimage mm
  rw [Tube.physicalMass,Measure.map_apply mm (zone_measurable Q.d m),
    Measure.restrict_apply mz,Measure.prod_apply (mz.inter ms)]
  apply lintegral_congr
  intro t
  congr 1
  ext x
  simp [zone,Tube.strip]

theorem Cut.mass (c : Cut χ) {I : Set ℝ} (m : MeasurableSet I)
    (supp : ∀ x ∉ I, χ x = 0) (l r : ℝ) :
    ENNReal.ofReal (∫ x in Icc l r, χ x) ≤ volume (I ∩ Ioo l r) := by
  rw [integral_Icc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal (c.cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (ae_of_all _ fun x => (c.range x).1)]
  have le (x) : ENNReal.ofReal (χ x) ≤ I.indicator (fun _ => (1 : ℝ≥0∞)) x := by
    by_cases hx : x ∈ I
    · rw [indicator_of_mem hx]
      exact (ENNReal.ofReal_le_ofReal (c.range x).2).trans_eq ENNReal.ofReal_one
    simp [supp x hx]
  apply (lintegral_mono le).trans
  rw [lintegral_indicator m,setLIntegral_const,Measure.restrict_apply m,one_mul]

theorem PieceData.two_masks (p : PieceData Q R K) (c : Cut χ) {I : Set ℝ}
    (m : MeasurableSet I) (supp : ∀ x ∉ I, χ x = 0) {φ : ℝ → ℝ}
    (a : Mask ψ g) (b : Mask φ g) (sep : ∀ x, ψ x + φ x ≤ 1) (mg : Measurable g)
    (law : TimeMeasure (Q.value R) R.first R.last ν) [SFinite (Q.withEnds R ν)] (h : ℝ) :
    gain Q R (testWeight Q χ ψ) h + gain Q R (testWeight Q χ φ) (-h) ≤
      ENNReal.ofReal |h| * Q.physicalMass R ν (zone Q.d I) +
        (error Q R χ ψ g K h + error Q R χ φ g K (-h)) := by
  apply (add_le_add (p.masked c a mg law h) (p.masked c b mg law (-h))).trans
  rw [abs_neg,add_add_add_comm,← mul_add,physical_strip _ _ _ m]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ bot_le) le_rfl
  have mw : Measurable (fun t => ENNReal.ofReal (testWeight Q χ ψ t)) :=
    ((c.continuous p.order).mul a.cont).measurable.ennreal_ofReal
  unfold weightedCost
  rw [← lintegral_add_left mw]
  apply lintegral_mono
  intro t
  have nz := (c.range_aperture p.order t).1
  simp only [testWeight]
  rw [← ENNReal.ofReal_add (mul_nonneg nz (a.range t).1) (mul_nonneg nz (b.range t).1),
    ← mul_add]
  exact (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right nz (sep t))).trans (c.mass m supp ..)
end SquarePacking.WastedSpace.SharpWaste.Spans
