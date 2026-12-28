module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Sections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Averaging a high-tile buffer over all sample positions
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

/-- A section buffer of radius a sees each physical point for a set
of section positions of length 2a. The exceptional set is independent
of any later choice of a subregion of A. -/
theorem buffer_area (A : Set Point) (j : TransportDirection) {a t v : ℝ}
    (pt : 0 < t)
    (cost : ENNReal.ofReal (2 * a) * volume A ≤ ENNReal.ofReal t * ENNReal.ofReal v) :
    ∃ Y : Set ℝ, MeasurableSet Y ∧ volume Y ≤ ENNReal.ofReal v ∧
      ∀ y ∉ Y, volume (A ∩ {z | |transverse j z - y| ≤ a}) ≤ ENNReal.ofReal t := by
  let S := fun y => {z : Point | |transverse j z - y| ≤ a}
  let f := fun y => (S y).indicator (fun _ => (1 : ℝ≥0∞))
  have cj : Continuous (transverse j) := by
    cases j
    · exact continuous_fst
    · exact continuous_snd
  have mf : Measurable (Function.uncurry f) := by
    exact measurable_const.indicator (measurableSet_le
      (((cj.measurable.comp measurable_snd).sub measurable_fst).norm) measurable_const)
  have sum (z : Point) : (∫⁻ y, f y z) = ENNReal.ofReal (2 * a) := by
    have eq : (fun y => f y z) =
        (Icc (transverse j z - a) (transverse j z + a)).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext y
      have iff : z ∈ S y ↔ y ∈ Icc (transverse j z - a) (transverse j z + a) := by
        change |transverse j z - y| ≤ a ↔ _
        rw [abs_le,mem_Icc]
        constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
      by_cases hit : z ∈ S y
      · rw [show f y z = 1 from indicator_of_mem hit _,indicator_of_mem (iff.mp hit)]
      exact (indicator_of_notMem hit _).trans (indicator_of_notMem (mt iff.mpr hit) _).symm
    rw [eq,lintegral_indicator measurableSet_Icc,setLIntegral_const,one_mul,Real.volume_Icc,
      show transverse j z + a - (transverse j z - a) = 2 * a by ring]
  let g := fun y => ∫⁻ z in A, f y z
  have mg : Measurable g := mf.lintegral_prod_right
  have total : (∫⁻ y, g y) ≤ ENNReal.ofReal t * ENNReal.ofReal v := by
    unfold g
    rw [lintegral_lintegral_swap mf.aemeasurable]
    simp_rw [sum,setLIntegral_const]
    exact cost
  let Y := {y | ENNReal.ofReal t ≤ g y}
  have my : MeasurableSet Y := measurableSet_le measurable_const mg
  refine ⟨Y,my,?_,?_⟩
  · apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr pt).ne'
      ENNReal.ofReal_ne_top).mp
    rw [← setLIntegral_const]
    exact (setLIntegral_mono' (g := g) my (fun _ h => h)).trans
      ((setLIntegral_le_lintegral Y g).trans total)
  intro y out
  have h : g y ≤ ENNReal.ofReal t := le_of_not_ge out
  have m : MeasurableSet (S y) :=
    measurableSet_le ((cj.measurable.sub measurable_const).norm) measurable_const
  simpa only [g,f,lintegral_indicator m,setLIntegral_const,one_mul,Measure.restrict_apply m,
    inter_comm (S y) A] using h

def material {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (p : ℝ) :=
  {z : Point | ∃ i, p ≤ (P.tile i).inclination ∧ z ∈ (P.tile i).closedTile}

theorem near_center {Q : UnitSquare} {z : Point} (hz : z ∈ Q.closedTile)
    (j : TransportDirection) : |transverse j Q.center - transverse j z| ≤ 1 := by
  have h := Q.closedTile_subset_disk hz
  change dist (Complex.measurableEquivRealProd.symm z)
    (Complex.measurableEquivRealProd.symm Q.center) < 1 at h
  rw [dist_comm,dist_eq_norm] at h
  cases j
  · exact (Complex.abs_re_le_norm _).trans h.le
  · exact (Complex.abs_im_le_norm _).trans h.le

/-- Both projections have order at most R. This estimate on the entire
board is used only for picking the two cuts. -/
theorem high_area {M c : ℝ} (pm : 0 < M) (pc : 0 < c) :
    ∃ D > (0 : ℝ), ∀ {x : ℝ}, 0 < x → ∀ {n : ℕ} (P : Packing (Fin n) (x ^ 30) (x ^ 30)),
      P.waste ≤ M * x ^ 18 → volume (material P (c / x ^ 6)) ≤ ENNReal.ofReal (D * x ^ 48) := by
  obtain ⟨D,pd,get⟩ := projection_width pm pc
  refine ⟨D^2,by positivity,?_⟩
  intro x px n P w
  obtain ⟨X,_,cx,gx⟩ := get px P w .vertical
  obtain ⟨Y,_,cy,gy⟩ := get px P w .horizontal
  have sub : material P (c / x ^ 6) ⊆ X ×ˢ Y := by
    rintro z ⟨i,high,hz⟩
    constructor
    · by_contra out
      exact (not_lt.mpr ((near_center hz .vertical).trans (by norm_num))) (gx _ out i high)
    · by_contra out
      exact (not_lt.mpr ((near_center hz .horizontal).trans (by norm_num))) (gy _ out i high)
  have size := measure_mono (μ := volume) sub
  have rect : volume (X ×ˢ Y) = volume X * volume Y := Measure.prod_prod X Y
  rw [rect] at size
  apply (size.trans (mul_le_mul cx cy bot_le bot_le)).trans
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)

/-- The buffer radius is any fixed multiple of x¹², comparable to w
at fixed fractional part. Only a prescribed fraction of sample lines
is lost. The area tolerance may be arbitrarily small. -/
theorem high_buffers {M c B ε η : ℝ} (pm : 0 < M) (pc : 0 < c) (pb : 0 < B)
    (pe : 0 < ε) (ph : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ {n : ℕ} (P : Packing (Fin n) (x ^ 30) (x ^ 30)),
      P.waste ≤ M * x ^ 18 → ∀ j, ∃ Y : Set ℝ, MeasurableSet Y ∧
      volume Y ≤ ENNReal.ofReal (η * x ^ 30) ∧
      ∀ y ∉ Y, volume (material P (c / x ^ 6) ∩ {z | |transverse j z - y| ≤ B * x ^ 12}) ≤
        ENNReal.ofReal (ε * x ^ 36) := by
  obtain ⟨D,pd,get⟩ := high_area pm pc
  filter_upwards [eventually_gt_atTop (0 : ℝ),(tendsto_pow_atTop (by decide : 6 ≠ 0)).eventually
    (eventually_ge_atTop (2 * B * D / (ε * η)))] with x px big
  intro n P low j
  apply buffer_area _ _ (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_left (get px P low) bot_le)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < ε * η)).mp big)
    (show 0 ≤ x ^ 60 by positivity)]

end SquarePacking.WastedSpace.SharpWaste.Gap
