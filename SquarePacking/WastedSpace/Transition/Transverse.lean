module

public import SquarePacking.WastedSpace.Transition.Masks
public import SquarePacking.WastedSpace.SharpWaste.Charging.GapFamily
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Slit area in an actual trimmed contact -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste.Charging

variable {r η c w u : ℝ} {a b : UnitSquare}

private theorem period_width (hr : 0 ≤ r) (hu : r ≤ 1 / 2) (l : ℝ) :
    volume.real (Icc l (l + 1) ∩ {x : ℝ | Int.fract x < r}) ≤ 2 * r := by
  let J := {x : ℝ | Int.fract x < r}
  have m : MeasurableSet J := measurableSet_lt measurable_fract measurable_const
  have eq : volume.real (Icc l (l + 1) ∩ J) =
      ∫ x in Icc l (l + 1), J.indicator (fun _ => (1 : ℝ)) x := by
    rw [setIntegral_indicator m, setIntegral_const, smul_eq_mul, mul_one]
  rw [eq]
  apply le_trans _ (signal_period hr hu l).2.le
  apply integral_mono ((integrableOn_const measure_Icc_lt_top.ne).indicator m)
    (integrable_signal r _ _).abs
  intro x
  by_cases h : x ∈ J
  · have e : signal r x = 1 := by
      change Int.fract x < r at h
      simp [signal, retainedWeight, h.not_ge]
    simp only [indicator_of_mem h, e, abs_one, le_refl]
  rw [indicator_of_notMem h]
  exact abs_nonneg _

/-- Affine thickness is at most twice its midpoint value. The trimmed
interval is at most one period long by the margin on the lower face. -/
private theorem cut_area (hr : 0 ≤ r) (hu : r ≤ 1 / 2) (D : Segment a b η c w)
    (hd : Disjoint a.openTile b.openTile) :
    volume (stripGap a b c w ∩ {p : Point | Int.fract p.1 < r}) ≤
      ENNReal.ofReal (4 * r * thickness a b c) := by
  let J := {x : ℝ | Int.fract x < r}
  let I := band c w ∩ J
  have m : MeasurableSet J := measurableSet_lt measurable_fract measurable_const
  have mi : MeasurableSet I := measurableSet_Icc.inter m
  have hw := D.length
  have len : w ≤ 1 := by
    have lo := D.safe (c - w / 2) ⟨le_rfl, by linarith⟩
    have hi := D.safe (c + w / 2) ⟨by linarith, le_rfl⟩
    linarith only [lo.pos, (abs_le.mp lo.xa).1, (abs_le.mp hi.xa).2]
  have sub : I ⊆ Icc (c - w / 2) (c - w / 2 + 1) ∩ J :=
    inter_subset_inter (Icc_subset_Icc_right (by linarith)) Subset.rfl
  have fin : volume I ≠ ⊤ := ne_top_of_le_ne_top measure_Icc_lt_top.ne
    (measure_mono (show I ⊆ Icc (c - w / 2) (c + w / 2) from inter_subset_left))
  have width := (measureReal_mono sub
    (ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono inter_subset_left))).trans
      (period_width hr hu _)
  have bound (x : ℝ) (hx : x ∈ I) : thickness a b x ≤ 2 * thickness a b c := by
    have near : |x - c| ≤ w / 2 := abs_le.mpr ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
    have h := mul_le_mul_of_nonneg_right near (abs_nonneg (Real.tan b.angle - Real.tan a.angle))
    rw [← abs_mul] at h
    rw [thickness_affine a b x c]
    linarith only [(le_abs_self _).trans h, D.slope hd]
  have eq : stripGap a b c w ∩ {p : Point | Int.fract p.1 < r} =
      regionBetween (face a (1 / 2)) (face b (-(1 / 2))) I := by
    ext z
    simp only [stripGap, regionBetween, I, J, mem_inter_iff, mem_ofPred_eq]
    tauto
  have fi := ((continuous_face a (1 / 2)).integrableOn_Icc
    (μ := volume) (a := c - w / 2) (b := c + w / 2)).mono_set (show I ⊆ _ from inter_subset_left)
  have gi := ((continuous_face b (-(1 / 2))).integrableOn_Icc
    (μ := volume) (a := c - w / 2) (b := c + w / 2)).mono_set (show I ⊆ _ from inter_subset_left)
  rw [eq, Measure.volume_eq_prod, volume_regionBetween_eq_integral fi gi mi
    (fun x hx => (D.safe x hx.1).order hd)]
  apply ENNReal.ofReal_le_ofReal
  have h := setIntegral_mono_on (gi.sub fi) (integrableOn_const fin) mi bound
  rw [setIntegral_const, smul_eq_mul] at h
  apply h.trans
  linarith only [mul_le_mul_of_nonneg_right width (D.nonneg hd)]

/-- A perpendicular slit may intersect a paid gap. Its relative cost
is small uniformly for all retained widths above u. -/
theorem crossing {ι : Type*} {tile : ι → UnitSquare} {K : Contact ι}
    (hr : 0 ≤ r) (hu : r ≤ 1 / 2) (pu : 0 < u) (hw : u ≤ w)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (D : K.Valid tile η c w) {A : Set Point}
    (transverse : ∀ p ∈ A, p ∈ K.gap tile c w → Int.fract (K.normal.physical.symm p).1 < r) :
    volume.real (A ∩ K.gap tile c w) ≤ 4 * r / u * K.area tile c w := by
  let B := stripGap (K.low tile) (K.high tile) c w ∩ {p : Point | Int.fract p.1 < r}
  have sub : A ∩ K.gap tile c w ⊆ K.normal.physical.symm ⁻¹' B :=
    fun p hp => ⟨hp.2, transverse p hp.1 hp.2⟩
  have eq : ⇑K.normal.physical.symm = K.normal.physical := by cases K.normal <;> rfl
  have h := measure_mono (μ := volume) sub
  rw [eq, K.normal.volume_preimage_physical] at h
  have cost := h.trans (cut_area hr hu D.segment (D.disjoint hd))
  have nn := D.segment.nonneg (D.disjoint hd)
  have fin := ENNReal.toReal_mono ENNReal.ofReal_ne_top cost
  rw [ENNReal.toReal_ofReal (by positivity)] at fin
  apply fin.trans
  rw [Contact.area, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((div_mul_cancel₀ (4 * r) pu.ne').ge.trans (mul_le_mul_of_nonneg_left hw (by positivity))) nn

end SquarePacking.WastedSpace.Transition
