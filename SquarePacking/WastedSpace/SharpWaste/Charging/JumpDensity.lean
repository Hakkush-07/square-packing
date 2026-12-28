module

public import SquarePacking.WastedSpace.SharpWaste.Charging.LinePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Spreading a long jump along the nominal top edge

The line density has a unit transverse interval and the original
kernel. Its integral in the observation point and the transverse
coordinate counts exactly one jump in the assigned normal.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {tile : ι → UnitSquare} {d : TransportDirection}
    {p : Point} {x y ρ η : ℝ} {i j : ι} {δ M U e c a b : ℝ} {G : Family tile η}

def edgeInterval (tile : ι → UnitSquare) (d : TransportDirection) (i : ι) :=
  band (transverse tile d 1 i) 1

open Classical in
def Contact.line (K : Contact ι) (tile : ι → UnitSquare) (δ : ℝ)
    (d : TransportDirection) (p : Point) (x : ℝ) :=
  if K.normal = d then K.jump tile δ * (edgeInterval tile d K.lower).indicator
    (fun z => kernel d p z (topLevel tile d K.lower)) x else 0

def Family.lines (G : Family tile η) (δ : ℝ) (d : TransportDirection) (p : Point) (x : ℝ) :=
  ∑ K ∈ G.keys, K.line tile δ d p x

def Family.density (G : Family tile η) (δ : ℝ) (d : TransportDirection) (p : Point) :=
  ∫ x, G.lines δ d p x

theorem Contact.line_nn (K : Contact ι) (tile : ι → UnitSquare) (δ : ℝ)
    (d : TransportDirection) (p : Point) (x : ℝ) : 0 ≤ K.line tile δ d p x := by
  unfold line
  split
  · exact mul_nonneg (abs_nonneg _) (indicator_nonneg (fun _ _ => angleKernel_nonneg _) _)
  exact le_rfl

theorem Contact.line_int (K : Contact ι) (tile : ι → UnitSquare) (δ : ℝ)
    (d : TransportDirection) (p : Point) : Integrable (K.line tile δ d p) := by
  unfold line
  split_ifs
  · apply Integrable.const_mul
    apply (integrable_indicator_iff measurableSet_Icc).mpr
    exact (contDiff_angleKernel.continuous.comp (continuous_const.sub
      (d.physical.continuous.comp (continuous_id'.prodMk continuous_const)))).integrableOn_Icc
  exact integrable_zero _ _ _

theorem Family.lines_nn (G : Family tile η) (δ : ℝ) (d : TransportDirection) (p : Point) (x : ℝ) :
    0 ≤ G.lines δ d p x := Finset.sum_nonneg fun k _ => k.line_nn ..

theorem Family.lines_int (G : Family tile η) (δ : ℝ) (d : TransportDirection) (p : Point) :
    Integrable (G.lines δ d p) := integrable_finsetSum _ fun k _ => k.line_int ..

theorem Family.pays (h : Contact.mk d i j ∈ G.keys) (hx : x ∈ edgeInterval tile d i) :
    |signedCap δ (tile j) - signedCap δ (tile i)| * kernel d p x (topLevel tile d i) ≤
      G.lines δ d p x := by
  apply le_trans _ (Finset.single_le_sum (f := fun k => Contact.line k tile δ d p x)
    (fun k _ => k.line_nn ..) h)
  simp [Contact.line,Contact.jump,indicator_of_mem hx]

open Classical in
theorem Contact.mass (K : Contact ι) (tile : ι → UnitSquare) (δ : ℝ) (d : TransportDirection) :
    Integrable (fun p => ∫ x, K.line tile δ d p x) ∧
    (∫ p, ∫ x, K.line tile δ d p x) = if K.normal = d then K.jump tile δ else 0 := by
  by_cases h : K.normal = d
  case neg => simp [line,h]
  let I := edgeInterval tile d K.lower
  let z := fun x : ℝ => -(x, topLevel tile d K.lower)
  let f := fun p => angleKernel (d.physical p)
  have cf : Continuous f := contDiff_angleKernel.continuous.comp d.physical.continuous
  have fi : Integrable f := (physical_volume d).integrable_comp_of_integrable kernel_int
  have eq (p : Point) : (∫ x, K.line tile δ d p x) =
      K.jump tile δ * ∫ x in I, f (p + z x) := by
    simp only [line,h,↓reduceIte,integral_const_mul,integral_indicator measurableSet_Icc,
      f,z,kernel,map_add,map_neg,sub_eq_add_neg,I,edgeInterval,band]
  simp_rw [eq]
  have ms : Measurable z := (measurable_id'.prodMk measurable_const).neg
  have fin : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  obtain ⟨int,tot⟩ := integral_translates (volume.restrict I) ms cf.measurable fi
  refine ⟨int.const_mul _,?_⟩
  have mass : (∫ p, f p) = 1 := (integral_physical d angleKernel).trans kernel_mass
  rw [integral_const_mul,tot,mass,measureReal_restrict_apply_univ,ite_eq_left h]
  unfold I edgeInterval band
  rw [length_side _ (by norm_num)]
  ring

open Classical in
theorem Family.mass (G : Family tile η) (δ : ℝ) (d : TransportDirection) :
    Integrable (G.density δ d) ∧ (∫ p, G.density δ d p) =
      ∑ k ∈ G.keys, if k.normal = d then k.jump tile δ else 0 := by
  unfold density lines
  simp_rw [integral_finsetSum _ (fun k _ => Contact.line_int k tile δ d _)]
  exact ⟨integrable_finsetSum _ fun k _ => (k.mass tile δ d).1,
    (integral_finsetSum _ fun k _ => (k.mass tile δ d).1).trans
      (Finset.sum_congr rfl fun k _ => (k.mass tile δ d).2)⟩

theorem Family.two_directions (G : Family tile η) (δ : ℝ) :
    (∫ p, G.density δ .vertical p) + (∫ p, G.density δ .horizontal p) = G.jumps δ := by
  rw [(G.mass _ _).2, (G.mass _ _).2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by cases h : k.normal <;> simp

end SquarePacking.WastedSpace.SharpWaste.Charging
