module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Span
public import SquarePacking.WastedSpace.SharpWaste.Spans.Masked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sum of the wall rates on parallel pieces

The velocity difference uses only the integral of its transverse
derivative on the actual section. The two ramp costs telescope
because the open sections are disjoint.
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
variable {α : Type*} {S : Finset α} {T : α → Tube tile δ velField reading} {U : α → Work}
    {d : TransportDirection} {v : Point → ℝ} {A : ℝ}

def lineFlux (v : Point → ℝ) (t : ℝ) :=
  ∫⁻ x : ℝ, ENNReal.ofReal |transverseDerivative v (x,t)|

theorem flux_measurable (hv : ContDiff ℝ 1 v) : Measurable (lineFlux v) :=
  (continuous_transverseDerivative hv).abs.measurable.ennreal_ofReal.lintegral_prod_left'

theorem flux_estimate {a b : α → ℝ} (hv : ContDiff ℝ 1 v)
    (na : 0 ≤ A) (vel : ∀ p, |v p| ≤ A)
    (c : Gate χ) (t : ℝ) (ab : ∀ i ∈ S, a i ≤ b i) (sep : OrderedStrips S a b) :
    (∑ i ∈ S, ENNReal.ofReal |χ (b i) * v (b i,t) - χ (a i) * v (a i,t)|) ≤
      lineFlux v t + ENNReal.ofReal (A * 2) := by
  let D (x : ℝ) := |transverseDerivative v (x,t)|
  have cd : Continuous D :=
    (continuous_transverseDerivative hv).abs.comp (continuous_id'.prodMk continuous_const)
  have step (i) (hi : i ∈ S) :
      ENNReal.ofReal |χ (b i) * v (b i,t) - χ (a i) * v (a i,t)| ≤
        (∫⁻ x in Ioo (a i) (b i), ENNReal.ofReal (D x)) +
          ENNReal.ofReal (A * |χ (b i) - χ (a i)|) := by
    have key := section_variation hv t (right_mem_Icc.mpr (ab i hi))
    have h : |χ (b i) * v (b i,t) - χ (a i) * v (a i,t)| ≤
        (∫ x in Icc (a i) (b i), D x) + A * |χ (b i) - χ (a i)| := by
      rw [show χ (b i) * v (b i,t) - χ (a i) * v (a i,t) =
        χ (b i) * (v (b i,t) - v (a i,t)) + v (a i,t) * (χ (b i) - χ (a i)) by ring]
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul,abs_of_nonneg (c.range (b i)).1]
      exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (c.range (b i)).2).trans key)
        (mul_le_mul_of_nonneg_right (vel _) (abs_nonneg _))
    apply (ENNReal.ofReal_le_ofReal h).trans
    have nn (x) : 0 ≤ D x := abs_nonneg _
    rw [integral_Icc_eq_integral_Ioo, ENNReal.ofReal_add
      (integral_nonneg (fun x => nn x)) (by positivity),
      ofReal_integral_eq_lintegral_ofReal (cd.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (ae_of_all _ nn)]
  apply (Finset.sum_le_sum step).trans
  rw [Finset.sum_add_distrib,← lintegral_biUnion_finset sep.disjoint
    (fun _ _ => measurableSet_Ioo),
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg na (abs_nonneg _)),
    ← Finset.mul_sum]
  exact add_le_add (setLIntegral_le_lintegral ..)
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (c.variation ab sep) na))

structure Pieces (S : Finset α) (T : α → Tube tile δ velField reading) (U : α → Work)
    (d : TransportDirection) (K : ℝ) : Prop where
  width : ∀ i ∈ S, (T i).a < (T i).b
  parallel : Parallel T
  axis : ∀ i ∈ S, (T i).d = d
  data : ∀ i ∈ S, PieceData (T i) (U i) K

theorem Pieces.rates (p : Pieces S T U d K)
    (hv : ContDiff ℝ 1 (d.sectionVelocity velField))
    (na : 0 ≤ A) (vel : ∀ z, |d.sectionVelocity velField z| ≤ A)
    (c : Gate χ) (t : ℝ) :
    (∑ i ∈ S, ENNReal.ofReal (rate (T i) (U i) χ t)) ≤
      lineFlux (d.sectionVelocity velField) t + ENNReal.ofReal (A * 2) := by
  classical
  let L := S.filter fun i => t ∈ Icc (U i).first (U i).last
  let a (i) := (T i).F.position t (T i).a
  let b (i) := (T i).F.position t (T i).b
  have mem {i} (hi : i ∈ L) := (Finset.mem_filter.mp hi).1
  have order (i) (hi : i ∈ L) : a i ≤ b i :=
    ((T i).F.strictMono_position t).monotone (p.data i (mem hi)).order
  have inside (i) (hi : i ∈ L) (x) (h : x ∈ Ioo (a i) (b i)) :
      (x,t) ∈ (T i).region := by
    have m := (p.data i (mem hi)).time (Finset.mem_filter.mp hi).2
    exact ⟨m.1,m.2,h.1,h.2⟩
  have sep : OrderedStrips L a b := by
    intro i hi j hj ne
    by_contra! h
    have wi := (T i).F.strictMono_position t (p.width _ (mem hi))
    have wj := (T j).F.strictMono_position t (p.width _ (mem hj))
    obtain ⟨x,l,u⟩ := exists_between (show max (a i) (a j) < min (b i) (b j) from
      max_lt (lt_min wi h.2) (lt_min h.1 wj))
    exact ne (p.parallel i j ((p.axis _ (mem hi)).trans (p.axis _ (mem hj)).symm) _
      (inside i hi x ⟨(max_lt_iff.mp l).1,(lt_min_iff.mp u).1⟩)
      (inside j hj x ⟨(max_lt_iff.mp l).2,(lt_min_iff.mp u).2⟩))
  rw [← Finset.sum_subset (show L ⊆ S from Finset.filter_subset ..) (by
    intro i hi out
    have no : t ∉ Icc (U i).first (U i).last := fun ht => out (Finset.mem_filter.mpr ⟨hi,ht⟩)
    simp [rate,indicator_of_notMem no])]
  apply le_trans _ (flux_estimate hv na vel c t order sep)
  apply Finset.sum_le_sum
  intro i hi
  rw [rate,indicator_of_mem (Finset.mem_filter.mp hi).2,wallRate,endpoint,endpoint,
    ← p.axis i (mem hi)]

end SquarePacking.WastedSpace.SharpWaste.Spans
