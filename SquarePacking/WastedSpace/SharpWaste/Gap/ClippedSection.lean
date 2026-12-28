module

public import SquarePacking.WastedSpace.SharpWaste.Gap.PairMotion
public import SquarePacking.WastedSpace.SharpWaste.Gap.FixedLabels
import Mathlib.Tactic.Linarith

/-! # The clipped pair integral on the observed part of a single leaf -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Filter Spans
open scoped Interval Topology

variable {v w g : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s}

variable {L c τ a l B d : ℝ} {T : Set ℝ} {A : Snapshot L c τ}

/-- Starting points whose averaging interval meets J. No choice
between open and closed endpoints of the observed run is needed. -/
def reaches (l : ℝ) (J : Set ℝ) :=
  {x | ∃ y ∈ J, x ≤ y ∧ y ≤ x + l}

theorem reaches_interval {J : Set ℝ} (conn : OrdConnected J) (nl : 0 ≤ l) :
    OrdConnected (reaches l J) := by
  constructor
  rintro x ⟨u,hu,_,ux⟩ y ⟨z,hz,yz,_⟩ t ⟨xt,ty⟩
  rcases le_total t u with h|h
  · exact ⟨u,hu,h,ux.trans (add_le_add xt le_rfl)⟩
  exact ⟨t,conn.out hu hz ⟨h,ty.trans yz⟩,le_rfl,le_add_of_nonneg_right nl⟩

def clippedAnchors (F : TransverseFlow v s) (G : TransverseFlow w s)
    (A : Snapshot L c τ) (side : Bool) (a l : ℝ) (T : Set ℝ) :=
  ({x ∈ Icc 0 L | G.position x a ∈ Icc 0 L ∧ crossingLabel G F a x ∈ T} ∩
    {x ∈ spanInterval L c side | x + l ∈ spanInterval L c side ∩ Icc 0 L}) \
      (reaches l (A.run false) ∪ reaches l (A.run true))

def clippedMean (D : ℝ → ℂ) (μ : Measure Point) (d x : ℝ) :=
  min d (pairMean D μ x)

theorem clippedMean_bounds (D : ℝ → ℂ) (μ : Measure Point) (nd : 0 ≤ d) (x : ℝ) :
    clippedMean D μ d x ∈ Icc 0 d :=
  ⟨le_min nd (pairMean_nonneg ..),min_le_left ..⟩

theorem clippedMean_measurable {D : ℝ → ℂ} (md : Measurable D) (μ : Measure Point)
    [SFinite μ] (d : ℝ) : Measurable (clippedMean D μ d) :=
  measurable_const.min (pairMean_measurable md μ)

variable {G : TransverseFlow w s}

theorem clippedAnchors_measurable (h : TransversePair F G) (A : Snapshot L c τ)
    (side : Bool) (a : ℝ) (nl : 0 ≤ l) (mt : MeasurableSet T) :
    MeasurableSet (clippedAnchors F G A side a l T) := by
  have m : MeasurableSet (spanInterval L c side) := measurableSet_uIcc
  exact ((measurableSet_Icc.inter (((G.continuous_trajectory a).measurable measurableSet_Icc).inter
      ((h.crossing_continuous a).measurable mt))).inter
      (m.inter ((measurable_id'.add measurable_const) (m.inter measurableSet_Icc)))).diff
    ((reaches_interval (A.interval false) nl).measurableSet.union
      (reaches_interval (A.interval true) nl).measurableSet)

theorem clippedAnchors_off {side : Bool} {x : ℝ} (hx : x ∈ clippedAnchors F G A side a l T) :
    Icc x (x + l) ⊆ spanInterval L c side ∧
    Disjoint (Icc x (x + l)) (A.run false ∪ A.run true) := by
  refine ⟨ordConnected_uIcc.out hx.1.2.1 hx.1.2.2.1,disjoint_left.mpr ?_⟩
  rintro u hu (mem|mem)
  · exact hx.2 (.inl ⟨u,mem,hu⟩)
  exact hx.2 (.inr ⟨u,mem,hu⟩)

theorem clipped_integrable {D : ℝ → ℂ} (md : Measurable D)
    (μ : Measure Point) [SFinite μ] (nd : 0 ≤ d) {X : Set ℝ} (fin : volume X ≠ ∞) :
    IntegrableOn (clippedMean D μ d) X := by
  apply (integrableOn_const (C := d) fin).mono'
    (clippedMean_measurable md μ d).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    obtain ⟨lo,hi⟩ := clippedMean_bounds D μ nd x
    rw [Real.norm_eq_abs,abs_of_nonneg lo]
    exact hi

/-- The entering labels are fixed once. This is the initial bound
on every leaf, including both ends of a missing strip. -/
theorem clipped_section (fixed : FixedLabels G F L B T) (A : Snapshot L c τ)
    (side : Bool) (a l : ℝ) {D : ℝ → ℂ} (md : Measurable D)
    (μ : Measure Point) [SFinite μ] (nd : 0 ≤ d) (nb : 0 ≤ B) :
    let X := clippedAnchors F G A side a l T
    (∫ x in X, clippedMean D μ d x) ∈ Icc 0 (d * B) := by
  intro X
  have size : volume X ≤ ENNReal.ofReal B :=
    (measure_mono (show X ⊆ {x ∈ Icc 0 L | G.position x a ∈ Icc 0 L ∧
      crossingLabel G F a x ∈ T} from fun _ hx => hx.1.1)).trans (fixed.2.2 a)
  have fin := size.trans_lt ENNReal.ofReal_lt_top
  refine ⟨integral_nonneg (fun x => (clippedMean_bounds D μ nd x).1),?_⟩
  apply (integral_mono (clipped_integrable md μ nd fin.ne) (integrableOn_const fin.ne)
    (fun x => (clippedMean_bounds D μ nd x).2)).trans
  rw [setIntegral_const,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono ENNReal.ofReal_ne_top size).trans_eq
    (ENNReal.toReal_ofReal nb)) nd

end SquarePacking.WastedSpace.SharpWaste.Gap
