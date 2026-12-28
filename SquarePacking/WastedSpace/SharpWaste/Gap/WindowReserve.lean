module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ShortCharge
public import SquarePacking.WastedSpace.SharpWaste.Gap.SlabPortions
import Mathlib.Tactic.Linarith

/-! # Charging the smooth demand left outside a reserved set
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Spans Real

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    {Q : Tube tile δ} {R : Work} {ν : Measure ℝ} {A : Set Point} {Y : Set ℝ}

/-- The times whose entire open transverse section lies in the region. -/
def covered (Q : Tube tile δ) (R : Work) (A : Set Point) :=
  {t ∈ Icc R.first R.last | ∀ z ∈ strip Q t, Q.d.physical (z,t) ∈ A}

theorem covered_closed (ha : IsClosed A) : IsClosed (covered Q R A) := by
  have eq : covered Q R A = Icc R.first R.last ∩
      ⋂ z : ℝ, ({t | z ∈ strip Q t}ᶜ ∪ {t | Q.d.physical (z,t) ∈ A}) := by
    ext t
    simp only [covered,mem_ofPred,mem_inter_iff,mem_iInter,mem_union,mem_compl_iff]
    simp [imp_iff_not_or]
  rw [eq]
  apply isClosed_Icc.inter
  apply isClosed_iInter
  intro z
  have op : IsOpen {t | z ∈ strip Q t} :=
    (isOpen_lt (Q.F.continuous_trajectory Q.a) continuous_const).inter
      (isOpen_lt continuous_const (Q.F.continuous_trajectory Q.b))
  exact op.isClosed_compl.union
    (ha.preimage (Q.d.physical.continuous.comp (continuous_const.prodMk continuous_id')))

/-- If one smooth site is removed, charge the whole interval of length at
most one to the enlarged region. The distance allowance is D + 1 + 2. -/
theorem covered_near {D a b t x : ℝ}
    (speed : ∀ p, ‖Q.d.sectionVelocity (capVelocity tile δ) p‖ ≤ 1)
    (width : ∀ u ∈ Icc R.first R.last, Q.width u ≤ D)
    (sub : Icc a b ⊆ Icc R.first R.last) (short : b - a ≤ 1)
    (ht : t ∈ Icc a b) (hx : x ∈ strip Q t)
    (removed : ¬ away A (Q.d.physical (x,t))) :
    Icc a b ⊆ covered Q R (Metric.cthickening (D + 3) A) := by
  unfold away at removed
  push Not at removed
  obtain ⟨p,hp,h⟩ := removed
  intro u hu
  refine ⟨sub hu,fun z hz => ?_⟩
  have near : |u - t| ≤ 1 := abs_le.mpr (by
    constructor <;> linarith only [short,hu.1,hu.2,ht.1,ht.2])
  apply Metric.mem_cthickening_of_dist_le _ _ _ _ hp
  exact (dist_triangle _ (Q.d.physical (x,t)) _).trans
    ((add_le_add (section_distance speed (width _ (sub hu)) hz hx near) h).trans
      (by linarith))

/-- The actual variation of each short smooth interval is a legitimate
reserve payment, with no endpoint cost at the observation boundary. -/
theorem reserve_cost (law : TimeMeasure (Q.value R) R.first R.last ν)
    {a b : ℝ} (la : R.first ≤ a) (ab : a ≤ b) (br : b ≤ R.last) (sub : Icc a b ⊆ Y) :
    variation Q.M (Q.value R) a b ≤
      (ENNReal.ofReal Q.M • (Q.withEnds R ν).restrict Y) (Ioc a b) := by
  rw [smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Icc_self.trans sub),Tube.withEnds,add_apply,
    Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr (Ioc_subset_Ioc la br),
    law _ _ la ab br]
  exact mul_le_mul_right (le_add_right le_rfl) _

end SquarePacking.WastedSpace.SharpWaste.Gap
