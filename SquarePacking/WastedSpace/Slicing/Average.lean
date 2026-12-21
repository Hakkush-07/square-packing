module

public import SquarePacking.WastedSpace.Slicing.Lines
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Integrating the six directional estimates -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.Slicing

open MeasureTheory Set Real
open scoped ENNReal

abbrev Dir := Fin 3 × Bool

def axes (i : Fin 3) : UnitSquare := ⟨0, -(i.val * (π / 6))⟩

/-- Direction (i,true) is perpendicular to (i,false). -/
def world (a : Dir) (p : Point) := (axes a.1).coord (if a.2 then p.swap else p)

theorem preserves (a : Dir) : MeasurePreserving (world a) volume volume := by
  rcases a with ⟨i,_|_⟩
  · exact (axes i).measurePreserving_coord
  exact (axes i).measurePreserving_coord.comp Measure.measurePreserving_swap

theorem world_sq (a : Dir) (p : Point) : (world a p).1 ^ 2 + (world a p).2 ^ 2 =
    p.1 ^ 2 + p.2 ^ 2 := by
  rcases a with ⟨i,_|_⟩ <;> simp [world,axes,UnitSquare.coord] <;>
    linear_combination (p.1 ^ 2 + p.2 ^ 2) * sin_sq_add_cos_sq (i.val * (π / 6))

variable {ι κ : Type*} [Finite ι] [Fintype κ] {S : ι → Set Point}
    {v : ι → ℝ} {d : κ → ℝ} {T : Dir → κ → Trace}

def slice (S : ι → Set Point) (a : Dir) (y : ℝ) (i : ι) :=
  {x : ℝ | world a (x,y) ∈ S i}

def loss (S : ι → Set Point) (a : Dir) (y : ℝ) :=
  volume.real (⋃ i, slice S a y i)ᶜ

private theorem loss_area (ms : ∀ i, MeasurableSet (S i)) (a : Dir)
    (fin : volume (⋃ i, S i)ᶜ ≠ ⊤) :
    Integrable (loss S a) ∧ (∫ y, loss S a y) = volume.real (⋃ i, S i)ᶜ := by
  let U := (⋃ i, S i)ᶜ
  have m : MeasurableSet U := (MeasurableSet.iUnion ms).compl
  have M := (preserves a).measurable m
  let f : Point → ℝ := (world a ⁻¹' U).indicator 1
  have hi : Integrable f volume := (integrable_indicator_iff M).mpr
    (integrableOn_const (by rw [(preserves a).measure_preimage m.nullMeasurableSet]; exact fin))
  have eq (y) : loss S a y = ∫ x, f (x,y) := by
    let g := fun x : ℝ => (x,y)
    have sub : (⋃ i, slice S a y i)ᶜ = g ⁻¹' (world a ⁻¹' U) := by
      ext; simp [slice,g,U]
    unfold loss
    rw [sub,← integral_indicator_one (M.preimage
      (show Measurable g from measurable_id.prodMk measurable_const))]
    rfl
  rw [funext eq]
  have hp : Integrable f ((volume : Measure ℝ).prod volume) := hi
  refine ⟨hp.integral_prod_right,?_⟩
  rw [← integral_prod_symm f hp]
  change (∫ z, (world a ⁻¹' U).indicator (1 : Point → ℝ) z) = _
  rw [integral_indicator_one M,(preserves a).measureReal_preimage m.nullMeasurableSet]

def allotment (S : ι → Set Point) (T : Dir → κ → Trace) (d : κ → ℝ) (a : Dir) (y : ℝ) :=
  fee (T a) d y + 16 * loss S a y

structure Sweep (S : ι → Set Point) (v : ι → ℝ) (T : Dir → κ → Trace) (d : κ → ℝ) : Prop where
  measurable : ∀ i, MeasurableSet (S i)
  bounded : ∃ L, (⋃ i, S i)ᶜ ⊆ rect L L
  nonneg : ∀ e, 0 ≤ d e
  lines : ∀ a y, LineChecks (slice S a y) v (T a) d y
  coverage : ∀ e, 3 / 5 ≤ ∑ a, volume.real (T a e).band
  cost : ∀ e, ∑ a, (T a e).r ≤ 17 / 64

namespace Sweep

variable (h : Sweep S v T d)
include h

omit [Finite ι] [Fintype κ] in
theorem finite : volume (⋃ i, S i)ᶜ ≠ ⊤ := by
  obtain ⟨L,sub⟩ := h.bounded
  exact measure_ne_top_of_subset sub (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne

theorem estimate (a y) :
    tests (T a) d y ≤ allotment S T d a y ∧
    ∀ i, ∀ x ∈ slice S a y i, 2 * v i ≤ allotment S T d a y := by
  apply line_bound (h.lines a y)
    (fun i => (h.measurable i).preimage
      ((preserves a).measurable.comp (measurable_id.prodMk measurable_const))) h.nonneg
  obtain ⟨L,sub⟩ := h.bounded
  refine measure_ne_top_of_subset (μ := (volume : Measure ℝ))
    (s := Icc (-(2 * L)) (2 * L)) ?_ measure_Icc_lt_top.ne
  intro x hx
  have mem : world a (x,y) ∈ (⋃ i, S i)ᶜ := by simpa [slice] using hx
  obtain ⟨⟨a₁,a₂⟩,a₃,a₄⟩ := sub mem
  apply abs_le.mp
  have eq := world_sq a (x,y)
  simp only at eq
  apply abs_le_of_sq_le_sq _ (by linarith)
  nlinarith [sq_nonneg y]

theorem total (a) :
    Integrable (allotment S T d a) ∧
    (∫ y, allotment S T d a y) =
      (∑ e, d e * (T a e).r) + 16 * volume.real (⋃ i, S i)ᶜ := by
  obtain ⟨int,eq⟩ := loss_area h.measurable a h.finite
  have hp e := peak_area (d e) (T a e).z (T a e).pos
  have hf : Integrable (fee (T a) d) :=
    integrable_finsetSum _ fun e _ => (hp e).1
  refine ⟨hf.add (int.const_mul 16),?_⟩
  unfold allotment
  rw [integral_add hf (int.const_mul 16),integral_const_mul,eq]
  unfold fee
  rw [integral_finsetSum _ (fun e _ => (hp e).1)]
  simp only [(hp _).2]

theorem bound : (∑ a, ∫ y, allotment S T d a y) ≤ 173 * volume.real (⋃ i, S i)ᶜ := by
  let A (a) := ∫ y, allotment S T d a y
  have low (a) : (∑ e, d e * volume.real (T a e).band) ≤ A a := by
    have hi e : Integrable ((T a e).band.indicator (fun _ => d e)) :=
      (integrable_indicator_iff (T a e).measurable).mpr (integrableOn_const (T a e).finite)
    have le := integral_mono (integrable_finsetSum Finset.univ fun e _ => hi e)
      (h.total a).1 (fun y => (h.estimate a y).1)
    rw [integral_finsetSum _ (fun e _ => hi e)] at le
    simpa only [integral_indicator_const _ (T a _).measurable,smul_eq_mul,mul_comm,A] using le
  have comp : (∑ e, d e) * (3 / 5) ≤ ∑ a, A a := by
    refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) fun a _ => low a)
    rw [Finset.sum_comm,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro e _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.coverage e) (h.nonneg e)
  have up : (∑ a, A a) ≤ (∑ e, d e) * (17 / 64) + 96 * volume.real (⋃ i, S i)ᶜ := by
    simp only [A,(h.total _).2,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul]
    rw [Finset.sum_comm,Finset.sum_mul]
    apply add_le_add
    · apply Finset.sum_le_sum
      intro e _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h.cost e) (h.nonneg e)
    norm_num
    exact le_of_eq (by ring)
  change (∑ a, A a) ≤ _
  linarith only [comp,up,show 0 ≤ volume.real (⋃ i, S i)ᶜ from measureReal_nonneg]

end Sweep
end SquarePacking.WastedSpace.Slicing
