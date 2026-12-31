module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The half factor for a signed return

A test weight can change between two sections. Use its minimum on
the intervening active times for the variation term. The signed
difference of the two weighted values will cancel by translation.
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

private theorem scalar {x y p q b c d : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (px : b * x ≤ p * x) (qy : b * y ≤ q * y)
    (ux : (p - b) * x ≤ c) (uy : (q - b) * y ≤ d) :
    2 * p * max (x - y) 0 + q * y ≤ p * x + b * |x - y| + (c + d) := by
  rcases le_total x y with h | h
  · rw [max_eq_right (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  rw [max_eq_left (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr h)]
  by_cases hz : x = 0
  · have := le_antisymm (h.trans_eq hz) hy
    subst y x
    simp only [mul_zero,sub_zero,add_zero,zero_add] at *
    linarith
  have le := le_of_mul_le_mul_right px (lt_of_le_of_ne hx (Ne.symm hz))
  linarith only [mul_le_mul_of_nonneg_right le hy,ux,uy]

def windowBill (μ : Measure ℝ) (w : ℝ → ℝ) (t s : ℝ) :=
  ∫⁻ u in uIcc t s, ENNReal.ofReal (w u) ∂μ

theorem signed_step (law : TimeMeasure (Q.value R) R.first R.last ν)
    (t s : ℝ) {w : ℝ → ℝ} (cw : Continuous w) (nw : ∀ u, 0 ≤ w u)
    (nn : ∀ u, 0 ≤ trace Q R u)
    {e : ℝ → ℝ} (ne : ∀ u, 0 ≤ e u)
    (cost : ∀ x ∈ uIcc t s, ∀ u ∈ uIcc t s ∩ Icc R.first R.last,
      (w x - w u) * trace Q R x ≤ e x) :
    ENNReal.ofReal (2 * w t * max (trace Q R t - trace Q R s) 0) +
      ENNReal.ofReal (w s * trace Q R s) ≤
    ENNReal.ofReal (w t * trace Q R t) + windowBill (Q.withEnds R ν) w t s +
      (ENNReal.ofReal (e t) + ENNReal.ofReal (e s)) := by
  let I := uIcc t s ∩ Icc R.first R.last
  have z {x : ℝ} (hx : x ∈ uIcc t s) (no : x ∉ I) : trace Q R x = 0 :=
    indicator_of_notMem (fun h => no ⟨hx,h⟩) _
  by_cases h : I.Nonempty
  case neg =>
    rw [z left_mem_uIcc (fun m => h ⟨_,m⟩),z right_mem_uIcc (fun m => h ⟨_,m⟩)]
    simp
  obtain ⟨u,hu,least⟩ := (isCompact_uIcc.inter isCompact_Icc).exists_isMinOn h cw.continuousOn
  have low {x : ℝ} (hx : x ∈ uIcc t s) : w u * trace Q R x ≤ w x * trace Q R x := by
    by_cases yes : x ∈ I
    · exact mul_le_mul_of_nonneg_right (least yes) (nn x)
    rw [z hx yes,mul_zero,mul_zero]
  have key := scalar (nn t) (nn s) (low left_mem_uIcc) (low right_mem_uIcc)
    (cost t left_mem_uIcc u hu) (cost s right_mem_uIcc u hu)
  have bill : ENNReal.ofReal (w u * |trace Q R t - trace Q R s|) ≤
      windowBill (Q.withEnds R ν) w t s := by
    rw [ENNReal.ofReal_mul (nw u)]
    apply (mul_le_mul_of_nonneg_left (trace_change law t s) bot_le).trans
    rw [← setLIntegral_const]
    exact (setLIntegral_mono' (measurableSet_uIcc.inter measurableSet_Icc)
      (g := fun v => ENNReal.ofReal (w v)) fun v hv =>
        ENNReal.ofReal_le_ofReal (least hv)).trans (lintegral_mono_set inter_subset_left)
  have p := nw t
  have q := nw s
  have a := nn t
  have b := nn s
  have c := nw u
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply (ENNReal.ofReal_le_ofReal key).trans
  rw [ENNReal.ofReal_add (by positivity) (add_nonneg (ne t) (ne s)),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (ne t) (ne s)]
  exact add_le_add (add_le_add le_rfl bill) le_rfl

end SquarePacking.WastedSpace.SharpWaste.Spans
