module

public import SquarePacking.WastedSpace.SharpWaste.Spans.LowCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Selecting a retained label with two small costs

One price is constant throughout a cell. The other varies within it.
Allow an additional exceptional set, chosen after the packing.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

variable {S : Finset ℤ} {W L A H B D X : ℝ}

theorem good_label (pw : 0 < W) (pa : 0 < A) (ph : 0 < H)
    (nx : 0 ≤ X) (nb : 0 ≤ B) (nd : 0 ≤ D)
    {E : Set ℝ} (size : volume E ≤ ENNReal.ofReal X)
    (cover : ∀ x ∈ Icc 0 L, x ∉ E → ∃ i : ↥S, x ∈ Icc (edge W i) (edge W (i.val + 1)))
    {price : ↥S → ℝ} (nn : ∀ i, 0 ≤ price i) (bill : ∑ i, W * price i ≤ B)
    {err : ↥S → ℝ → ℝ≥0∞}
    (cost : (∑ i : ↥S, ∫⁻ y in labels W i, err i y) ≤ ENNReal.ofReal D)
    (room : X + (B / A + D / H) < L) :
    ∃ i : ↥S, ∃ x ∈ Icc 0 L, x ∉ E ∧ x ∈ labels W i ∧ price i ≤ A ∧
      err i x ≤ ENNReal.ofReal H := by
  classical
  by_contra fail
  let Y := toMeasurable volume E
  let cell := fun i : ↥S => Icc (edge W i) (edge W (i.val + 1)) ∩ (Icc 0 L \ Y)
  have covered : Icc 0 L ⊆ Y ∪ ⋃ i ∈ (Finset.univ : Finset ↥S), cell i := by
    intro x hx
    by_cases hy : x ∈ Y
    · exact Or.inl hy
    obtain ⟨i,m⟩ := cover x hx (fun h => hy (subset_toMeasurable volume E h))
    exact Or.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,m,hx,hy⟩)
  have per (i : ↥S) : volume (cell i) ≤ ENNReal.ofReal (W * price i / A) +
      ENNReal.ofReal H⁻¹ * (∫⁻ y in labels W i, err i y) := by
    by_cases small : price i ≤ A
    · apply le_add_left
      let U := labels W i ∩ (Icc 0 L \ Y)
      have eq : U =ᵐ[volume] cell i := Ioo_ae_eq_Icc.inter (by rfl)
      rw [← measure_congr eq]
      have m : MeasurableSet U :=
        measurableSet_Ioo.inter (measurableSet_Icc.diff (measurableSet_toMeasurable ..))
      have lower : (∫⁻ _ in U, ENNReal.ofReal H) ≤ ∫⁻ y in labels W i, err i y := by
        apply le_trans _ (lintegral_mono_set (show U ⊆ labels W i from inter_subset_left))
        apply setLIntegral_mono' m
        rintro x ⟨label,hx,out⟩
        exact le_of_not_ge fun h =>
          fail ⟨i,x,hx,fun e => out (subset_toMeasurable volume E e),label,small,h⟩
      rw [setLIntegral_const] at lower
      apply le_trans _ (mul_le_mul_right lower (ENNReal.ofReal H⁻¹))
      rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ ph.ne',
        ENNReal.ofReal_one,one_mul]
    apply le_add_right
    apply (measure_mono (inter_subset_left (s := Icc (edge W i) (edge W (i.val + 1)))
      (t := Icc 0 L \ Y))).trans
    rw [Real.volume_Icc,cell_width]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ pa).mpr
      (mul_le_mul_of_nonneg_left (le_of_not_ge small) pw.le))
  have h := (measure_mono covered).trans ((measure_union_le ..).trans
    (add_le_add (show volume Y ≤ ENNReal.ofReal X by
      unfold Y; rwa [measure_toMeasurable])
      ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ => per i))))
  rw [Real.volume_Icc,sub_zero,Finset.sum_add_distrib,← Finset.mul_sum,
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (mul_nonneg pw.le (nn i)) pa.le),
    ← Finset.sum_div] at h
  have k := h.trans (add_le_add le_rfl (add_le_add
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right bill pa.le))
    (mul_le_mul_right cost _)))
  rw [← ENNReal.ofReal_mul (by positivity),inv_mul_eq_div,
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add nx
      (by positivity)] at k
  exact room.not_ge ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp k)

end SquarePacking.WastedSpace.SharpWaste.Spans
