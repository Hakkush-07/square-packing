module

public import SquarePacking.Covering.Circle
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-! # Phase primitives for measures with atoms

The kernel is the negative fractional part. A left perturbation of the
initial point counts both endpoints of a closed arc, including a singleton.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.Covering

def primitive (ν : Measure ℝ) (t : ℝ) := ∫ x, -Int.fract (t - x) ∂ν

def discrepancy (ν : Measure ℝ) := sSup {d | ∃ u v, d = primitive ν v - primitive ν u}

def closedArc (u v : ℝ) : Set ℝ := ⋃ j : ℤ, Icc (u - j) (v - j)

def Steps (ν : Measure ℝ) (E : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → WindowStep (primitive ν) E s

variable {ν : Measure ℝ} [IsFiniteMeasure ν]

private theorem kernel (x t : ℝ) : -1 ≤ -Int.fract (t - x) ∧ -Int.fract (t - x) ≤ 0 :=
  ⟨neg_le_neg (Int.fract_lt_one _).le, neg_nonpos.mpr (Int.fract_nonneg _)⟩

private theorem kernel_int (ν : Measure ℝ) [IsFiniteMeasure ν] (t : ℝ) :
    Integrable (fun x => -Int.fract (t - x)) ν :=
  (integrable_const (1 : ℝ)).mono'
    ((measurable_const.sub measurable_id).fract.neg.aestronglyMeasurable)
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(kernel x t).1, (kernel x t).2.trans zero_le_one⟩)

theorem primitive_bounds (ν : Measure ℝ) [IsFiniteMeasure ν] (t : ℝ) :
    -ν.real univ ≤ primitive ν t ∧ primitive ν t ≤ 0 := by
  refine ⟨?_, integral_nonpos fun x => (kernel x t).2⟩
  simpa [primitive] using integral_mono (integrable_const (-1 : ℝ)) (kernel_int ν t)
    (fun x => (kernel x t).1)

private theorem differences_bdd (ν : Measure ℝ) [IsFiniteMeasure ν] :
    BddAbove {d | ∃ u v, d = primitive ν v - primitive ν u} := by
  refine ⟨ν.real univ, ?_⟩
  rintro _ ⟨u, v, rfl⟩
  linarith [(primitive_bounds ν u).1, (primitive_bounds ν v).2]

theorem primitive_sub_le (ν : Measure ℝ) [IsFiniteMeasure ν] (u v : ℝ) :
    primitive ν v - primitive ν u ≤ discrepancy ν :=
  le_csSup (differences_bdd ν) ⟨u, v, rfl⟩

theorem discrepancy_nonneg (ν : Measure ℝ) [IsFiniteMeasure ν] : 0 ≤ discrepancy ν := by
  simpa using primitive_sub_le ν 0 0

private theorem kernel_drop {u v : ℝ} (le : u ≤ v) (x : ℝ) :
    -Int.fract (u - x) ≤ -Int.fract (v - x) + (v - u) := by
  have flo : (⌊u - x⌋ : ℝ) ≤ ⌊v - x⌋ := by
    exact_mod_cast Int.floor_mono (sub_le_sub_right le x)
  unfold Int.fract
  linarith

theorem primitive_measurable (ν : Measure ℝ) [IsFiniteMeasure ν] :
    StronglyMeasurable (primitive ν) :=
  StronglyMeasurable.integral_prod_right (ν := ν)
    (measurable_fst.sub measurable_snd).fract.neg.stronglyMeasurable

theorem primitive_phase (ν : Measure ℝ) [IsFiniteMeasure ν] :
    PhaseBounds (primitive ν) (ν.real univ) := by
  refine ⟨measureReal_nonneg, ?_, ?_, ?_⟩
  · intro t
    unfold primitive
    simp_rw [add_sub_right_comm t 1, Int.fract_add_one]
  · intro u v
    have meas := primitive_measurable ν
    apply (intervalIntegrable_const (c := ν.real univ)).mono_fun meas.aestronglyMeasurable
    apply ae_of_all
    intro x
    simp only [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact abs_le.mpr ⟨(primitive_bounds ν x).1, (primitive_bounds ν x).2.trans measureReal_nonneg⟩
  · intro u v le
    have bound := integral_mono (kernel_int ν u)
      ((kernel_int ν v).add (integrable_const (v - u))) (kernel_drop le)
    rw [integral_add' (kernel_int ν v) (integrable_const (v - u)), integral_const, smul_eq_mul]
      at bound
    exact bound

theorem Steps.phase {E : ℝ} (step : Steps ν E) (he : 0 ≤ E) :
    Phase (primitive ν) (ν.real univ) E :=
  ⟨primitive_phase ν, he, step⟩

theorem Steps.bound {E u : ℝ} (step : Steps ν E) (he : 0 ≤ E) (hu : 0 < u)
    (small : u ≤ 1 / 4) : discrepancy ν ≤ 16 * ν.real univ * u ^ 2 + 11 * E / u := by
  refine csSup_le ⟨_, 0, 0, rfl⟩ ?_
  rintro _ ⟨x, y, rfl⟩
  exact (step.phase he).oscillation hu small x y

/-- Pass from local differences to closed arcs by approaching the left
endpoint from below. This also applies to a single allowed step. -/
theorem closedArc_of_local (ν : Measure ℝ) [IsFiniteMeasure ν] {u v h C : ℝ}
    (le : u ≤ v) (hh : 0 < h)
    (bound : ∀ w ∈ Ico (u - h) u, primitive ν v - primitive ν w ≤ C) :
    ν.real (closedArc u v) ≤ (v - u) * ν.real univ + C := by
  let A := closedArc u v
  have meas : MeasurableSet A := MeasurableSet.iUnion fun _ => measurableSet_Icc
  have limit (ε : ℝ) (he : 0 < ε) (small : ε ≤ h) :
      ν.real A ≤ (v - u) * ν.real univ + C + ε * ν.real univ := by
    let w := u - ε
    have point (x : ℝ) : A.indicator (fun _ => (1 : ℝ)) x ≤
        -Int.fract (v - x) - -Int.fract (w - x) + (v - w) := by
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
        obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        have lo : ⌊w - x⌋ < j := Int.floor_lt.mpr (by unfold w; linarith [hj.1])
        have hi : j ≤ ⌊v - x⌋ := Int.le_floor.mpr (by linarith [hj.2])
        have jump : (⌊w - x⌋ : ℝ) + 1 ≤ ⌊v - x⌋ := by
          exact_mod_cast Int.add_one_le_iff.mpr (lo.trans_le hi)
        unfold Int.fract
        linarith
      rw [indicator_of_notMem hx]
      linarith only [kernel_drop (show w ≤ v by unfold w; linarith) x]
    have diff := bound w ⟨by unfold w; linarith, by unfold w; linarith⟩
    have bound := integral_mono ((integrable_const _).indicator meas)
      (((kernel_int ν v).sub (kernel_int ν w)).add (integrable_const (v - w))) point
    rw [integral_indicator_const _ meas, smul_eq_mul, mul_one,
      integral_add' ((kernel_int ν v).sub (kernel_int ν w)) (integrable_const _),
      integral_sub' (kernel_int ν v) (kernel_int ν w), integral_const, smul_eq_mul] at bound
    unfold primitive at diff
    unfold w at bound diff
    linarith only [bound, diff]
  by_contra! bad
  let g := ν.real A - ((v - u) * ν.real univ + C)
  have hp : 0 < g := sub_pos.mpr bad
  obtain ⟨ε, he, hε⟩ := exists_between (show 0 < min h (g / (ν.real univ + 1)) by positivity)
  obtain ⟨small, upper⟩ := lt_min_iff.mp hε
  rw [lt_div_iff₀ (by positivity)] at upper
  unfold g at upper
  linarith [limit ε he small.le]

/-- Arc upper bound including both endpoints. The case u = v
controls a complete congruence class of atoms. -/
theorem closedArc_le (ν : Measure ℝ) [IsFiniteMeasure ν] {u v : ℝ} (le : u ≤ v) :
    ν.real (closedArc u v) ≤ (v - u) * ν.real univ + discrepancy ν :=
  closedArc_of_local ν le zero_lt_one (fun w _ => primitive_sub_le ν w v)

end SquarePacking.Covering
