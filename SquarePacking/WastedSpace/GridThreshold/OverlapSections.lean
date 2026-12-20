module

public import SquarePacking.WastedSpace.GridThreshold.SlitSections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The hole pays for a cut through a short projection

The vertical section of the hole is at least 3/2 times the section of
the first overlap. The inequality remains true for any measurable set
of abscissae. A quarter turn gives the other short projection.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.GridTile

/-- Multiply the section length by cs to remove both denominators.
A negative span represents the empty interval. -/
private def span (c s x l r b t : ℝ) : ℝ :=
  min (c * (r - c * x)) (s * (t + s * x)) -
    max (c * (l - c * x)) (s * (b + s * x))

private theorem section_volume {θ : ℝ} (hc : 0 < Real.cos θ) (hs : 0 < Real.sin θ)
    (x l r b t : ℝ) :
    let c := Real.cos θ
    let s := Real.sin θ
    volume (Prod.mk x ⁻¹' intrinsicBox θ l r b t) =
      ENNReal.ofReal (span c s x l r b t / (c * s)) := by
  intro c s
  have cp : 0 < c := hc
  have sp : 0 < s := hs
  let L := max (c * (l - c * x)) (s * (b + s * x))
  let U := min (c * (r - c * x)) (s * (t + s * x))
  have e : Prod.mk x ⁻¹' intrinsicBox θ l r b t = Ioo (L / (c * s)) (U / (c * s)) := by
    ext y
    simp only [intrinsicBox, mem_preimage, mem_prod, mem_Ioo, UnitSquare.coord,
      Prod.fst_zero, Prod.snd_zero,sub_zero]
    change (l < x * c + y * s ∧ x * c + y * s < r) ∧
      b < -x * s + y * c ∧ -x * s + y * c < t ↔ _
    rw [div_lt_iff₀ (mul_pos cp sp), lt_div_iff₀ (mul_pos cp sp)]
    unfold L U
    rw [max_lt_iff,lt_min_iff]
    have scale (u v k : ℝ) (hk : 0 < k) : u < v ↔ k * u < k * v :=
      (mul_lt_mul_iff_right₀ hk).symm
    rw [scale l _ c cp,scale _ r c cp,scale b _ s sp,scale _ t s sp]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩ <;> exact ⟨⟨by linarith,by linarith⟩,
      by linarith,by linarith⟩
  rw [e,Real.volume_Ioo,← sub_div]
  rfl

/-- The overlap span is bounded by c(1-c) and by the two distances
to the tips. These three bounds cover all four possible pairs of sides
cut by the line through the hole. -/
private theorem span_comparison {c s a b : ℝ} (hc : 0 < c) (hs : 0 < s) (sc : s ≤ c)
    (small : s ≤ 1 / 2) (unit : c ^ 2 + s ^ 2 = 1)
    (ha : 2 * a = c + s - 1) (hb : 2 * b = 1 - c + s) (x : ℝ) :
    3 * span c s x a b a (1 - b) ≤ 2 * span c s x (-a) a (-a) a := by
  let w := span c s x a b a (1 - b)
  have cl : c ≤ 1 := by nlinarith [sq_nonneg s,sq_nonneg (c - 1)]
  have ap : 0 ≤ a := by nlinarith [mul_pos hc hs,sq_nonneg (c + s - 1)]
  have tip₁ : c * b - s * a = a := by
    linear_combination c / 2 * hb - (s + 1) / 2 * ha - unit / 2
  have tip₂ : s * (1 - b) - c * a = a := by
    linear_combination -(c + 1) / 2 * ha - s / 2 * hb - unit / 2
  have short : w ≤ c * (1 - c) := by
    have e : b - a = 1 - c := by linarith
    unfold w span
    refine (sub_le_sub (min_le_left ..) (le_max_left ..)).trans_eq ?_
    rw [← mul_sub,show b - c * x - (a - c * x) = b - a by ring,e]
  have right : w ≤ a - x := by
    unfold w span
    refine (sub_le_sub (min_le_left ..) (le_max_right ..)).trans_eq ?_
    linear_combination tip₁ - x * unit
  have left : w ≤ a + x := by
    unfold w span
    refine (sub_le_sub (min_le_right ..) (le_max_left ..)).trans_eq ?_
    linear_combination tip₂ + x * unit
  have full : 3 * w ≤ 4 * s * a := by
    have e : 2 * s * a = (1 - c) * (1 + c - s) := by
      linear_combination s * ha + unit
    linarith only [e,short,mul_nonneg (sub_nonneg.mpr cl)
      (show 0 ≤ 2 - c - 2 * s by linarith)]
  have extra : w ≤ 2 * (a * (c + s) - a) := by
    have e : a * (c + s) - a = (1 - c) * (1 - s) := by
      linear_combination (c + s - 1) / 2 * ha + unit / 2
    linarith only [short,e,mul_nonneg (sub_nonneg.mpr cl)
      (show 0 ≤ 2 - c - 2 * s by linarith)]
  change 3 * w ≤ 2 * (min _ _ - max _ _)
  rcases min_choice (c * (a - c * x)) (s * (a + s * x)) with e | e <;>
    rcases max_choice (c * (-a - c * x)) (s * (-a + s * x)) with f | f <;>
    rw [e,f] <;>
    linarith only [full,extra,left,right,mul_le_mul_of_nonneg_right sc ap,
      congrArg (fun v => v * x) unit]

/-- Integrate the section comparison over any measurable cut through
the short projection of the first overlap rectangle. -/
theorem short_cut_area {θ : ℝ} (hc : 0 < Real.cos θ) (hs : 0 < Real.sin θ)
    (sc : Real.sin θ ≤ Real.cos θ) (small : Real.sin θ ≤ 1 / 2)
    {D : Set ℝ} (md : MeasurableSet D) :
    let a := (Real.cos θ + Real.sin θ - 1) / 2
    let b := (1 - Real.cos θ + Real.sin θ) / 2
    3 * volume.real (intrinsicBox θ a b a (1 - b) ∩ Prod.fst ⁻¹' D) ≤
      2 * volume.real (intrinsicBox θ (-a) a (-a) a ∩ Prod.fst ⁻¹' D) := by
  intro a b
  let X := intrinsicBox θ a b a (1 - b)
  let H := intrinsicBox θ (-a) a (-a) a
  let cut : Set Point := Prod.fst ⁻¹' D
  have mx : MeasurableSet X := measurable_intrinsicBox ..
  have mh : MeasurableSet H := measurable_intrinsicBox ..
  have mc : MeasurableSet cut := md.preimage measurable_fst
  have section_le (x : ℝ) :
      3 * volume (Prod.mk x ⁻¹' (X ∩ cut)) ≤ 2 * volume (Prod.mk x ⁻¹' (H ∩ cut)) := by
    by_cases h : x ∈ D
    · have cut_eq (A : Set Point) : Prod.mk x ⁻¹' (A ∩ cut) = Prod.mk x ⁻¹' A := by
        ext y
        exact and_iff_left h
      rw [cut_eq,cut_eq]
      unfold X H
      rw [section_volume hc hs,section_volume hc hs]
      have cmp := span_comparison hc hs sc small (Real.cos_sq_add_sin_sq θ)
        (a := a) (b := b) (by unfold a; ring) (by unfold b; ring) x
      have le := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right cmp (mul_pos hc hs).le)
      rw [mul_div_assoc,mul_div_assoc,ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at le
      norm_num at le
      exact le
    · have empty : Prod.mk x ⁻¹' (X ∩ cut) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ m => h m.2
      simp [empty]
  have total : 3 * volume (X ∩ cut) ≤ 2 * volume (H ∩ cut) := by
    rw [Measure.volume_eq_prod,Measure.prod_apply (mx.inter mc),Measure.prod_apply (mh.inter mc),
      ← lintegral_const_mul' _ _ (by norm_num),← lintegral_const_mul' _ _ (by norm_num)]
    exact lintegral_mono section_le
  have fin : volume (H ∩ cut) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left (intrinsicBox_finite θ (-a) a (-a) a)
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofNat,measureReal_def] using
    ENNReal.toReal_mono (by finiteness) total

/-- A clockwise quarter turn exchanges the overlaps and negates the
coordinate of the short projection. The slit must turn with the boxes. -/
theorem short_cut_area_swap {θ : ℝ} (hc : 0 < Real.cos θ) (hs : 0 < Real.sin θ)
    (sc : Real.sin θ ≤ Real.cos θ) (small : Real.sin θ ≤ 1 / 2)
    {D : Set ℝ} (md : MeasurableSet D) :
    let a := (Real.cos θ + Real.sin θ - 1) / 2
    let b := (1 - Real.cos θ + Real.sin θ) / 2
    3 * volume.real (intrinsicBox θ a (1 - b) (-b) (-a) ∩ Prod.snd ⁻¹' D) ≤
      2 * volume.real (intrinsicBox θ (-a) a (-a) a ∩ Prod.snd ⁻¹' D) := by
  intro a b
  let R := fun p : Point => (p.2,-p.1)
  have rot : MeasurePreserving R volume volume :=
    ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))).comp Measure.measurePreserving_swap
  have eqn (l r u v : ℝ) :
      volume.real (intrinsicBox θ u v (-r) (-l) ∩ Prod.snd ⁻¹' D) =
        volume.real (intrinsicBox θ l r u v ∩ Prod.fst ⁻¹' (Neg.neg ⁻¹' D)) := by
    have pre : R ⁻¹' (intrinsicBox θ u v (-r) (-l) ∩ Prod.snd ⁻¹' D) =
        intrinsicBox θ l r u v ∩ Prod.fst ⁻¹' (Neg.neg ⁻¹' D) := by
      ext p
      let q : UnitSquare := ⟨0,θ⟩
      have e : q.coord (R p) = ((q.coord p).2,-(q.coord p).1) := by
        ext <;> simp only [UnitSquare.coord,R,q,Prod.fst_zero,Prod.snd_zero] <;> ring
      simp only [intrinsicBox,mem_preimage,mem_inter_iff,mem_prod,mem_Ioo]
      change ((u < (q.coord (R p)).1 ∧ (q.coord (R p)).1 < v) ∧
        -r < (q.coord (R p)).2 ∧ (q.coord (R p)).2 < -l) ∧ -p.1 ∈ D ↔ _
      rw [e]
      simp only [neg_lt_neg_iff,q,and_comm,and_left_comm,and_assoc]
    rw [← pre,measureReal_def,measureReal_def,rot.measure_preimage
      ((measurable_intrinsicBox ..).inter (md.preimage measurable_snd)).nullMeasurableSet]
  rw [eqn a b a (1 - b)]
  have hole := eqn (-a) a (-a) a
  rw [neg_neg] at hole
  rw [hole]
  exact short_cut_area hc hs sc small (md.preimage measurable_neg)

end SquarePacking.WastedSpace.GridTile
