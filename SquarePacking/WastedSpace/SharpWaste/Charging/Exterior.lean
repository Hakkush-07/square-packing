module

public import SquarePacking.WastedSpace.SharpWaste.Charging.TimeMeasure
public import SquarePacking.WastedSpace.SharpWaste.Charging.VariationSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exterior buffers and truncation of long profiles

Interpolate even in the exterior. A one-unit safety margin on
each side is more than enough for the kernel and the slab ends.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

namespace Tube

variable {n : ℕ} {L δ K : ℝ} {P : Packing (Fin n) L L}
    {Q : Tube P.pinwheelCompletion δ} {R : Work}

theorem mean_zero (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    {t : ℝ} (out : t ≤ -1 ∨ L + 1 ≤ t) : Q.mean t = 0 := by
  let tile := P.pinwheelCompletion
  have hd := P.pinwheelCompletion_disjoint hl hl
  have zero (x : ℝ) : sectionAngle tile δ Q.d (x,t) = 0 := by
    rw [sectionAngle_eq]
    apply integral_eq_zero_of_ae
    apply ae_of_all
    intro z
    by_cases nz : angleKernel z = 0
    · exact mul_eq_zero_of_left nz _
    apply mul_eq_zero_of_right
    unfold rawAngle
    apply mul_eq_zero_of_right
    by_cases mem : ∃ i, Q.d.physical (x,t) - z ∈ (tile i).openTile
    · obtain ⟨i,hi⟩ := mem
      rw [tileField_of_mem tile hd _ hi,Function.comp_apply]
      have hz : (tile i).inclination = 0 := by
        by_contra hn
        have box := P.pinwheelCompletion_tilted i hn hi
        have inside : (Q.d.physical.symm (Q.d.physical (x,t) - z)).2 ∈ Icc 0 L := by
          generalize Q.d.physical (x,t) - z = p at box ⊢
          cases Q.d
          · exact box.2
          · exact box.1
        rw [map_sub,LinearIsometryEquiv.symm_apply_apply,Prod.snd_sub] at inside
        have near := abs_le.mp (kernel_small nz Q.d).2
        rcases out with left | right <;> linarith [inside.1,inside.2]
      rw [signedCap_eq hs (hz.trans_le hp.le)]
      exact abs_eq_zero.mp ((tile i).abs_signedAngle.trans hz)
    exact tileField_of_outside tile _ (not_exists.mp mem)
  change weightedMean Q.w Q.D Q.M
    (fun x => sectionAngle tile δ Q.d (Q.F.position t Q.a + x, t)) = 0
  simp only [weightedMean,zero,mul_zero,integral_zero,zero_div]

theorem patched_zero (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    {t : ℝ} (out : t ≤ -2 ∨ L + 2 ≤ t) :
    patched R.centers Q.discrepancy t = |0 - Q.slope| := by
  have zero (u : ℝ) (lo : t - 1 / 4 ≤ u) (hi : u ≤ t + 1 / 4) :
      Q.discrepancy u = |0 - Q.slope| := by
    have e : u ≤ -1 ∨ L + 1 ≤ u := out.imp (fun _ => by linarith) (fun _ => by linarith)
    rw [discrepancy,mean_zero hl hp hs e]
  unfold patched
  split
  case isFalse => exact zero _ (by linarith) (by linarith)
  case isTrue h =>
    have a := h.choose_spec.2.1
    have b := h.choose_spec.2.2
    rw [interpolate,zero (h.choose - 1 / 8) (by linarith) (by linarith),
      zero (h.choose + 1 / 8) (by linarith) (by linarith)]
    ring

theorem exterior_comparison (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (hk : 0 ≤ K) (eq : Q.transform = compareAt K Q.slope (Q.floor / Q.M))
    {t : ℝ} (out : t ≤ -2 ∨ L + 2 ≤ t) : Q.value R t = 0 := by
  rw [value_comparison eq,patched_zero hl hp hs out]
  exact le_antisymm ((comparison_upper ..).trans_eq abs_zero) (comparison_cap hk ..).1

theorem long_split (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (b : Q.Basic) (s : Q.slope = 0) (id' : Q.transform = id)
    (l : R.first ≤ -2) (r : L + 2 ≤ R.last) (μ : ℝ) :
    eVariationOn (fun t => min (Q.clipped R t) μ) univ +
      eVariationOn (fun t => cut μ (Q.clipped R t)) univ =
        eVariationOn (Q.value R) (Icc R.first R.last) := by
  have eq : Q.value R = Q.clipped R := by unfold value profile; rw [id']; rfl
  have zero (t : ℝ) (out : t ≤ -2 ∨ L + 2 ≤ t) : Q.clipped R t = 0 := by
    rw [clipped,patched_zero hl hp hs out,s,sub_zero,abs_zero,cut,
      max_eq_right (sub_nonpos.mpr (div_nonneg b.floor b.weight.pos.le))]
  have lr : R.first ≤ R.last := by linarith
  have same : Q.clipped R ∘ stopTime R.first R.last = Q.clipped R := by
    funext t
    simp only [Function.comp_apply]
    rcases lt_or_ge t R.first with h | h
    · rw [stopTime,max_eq_left ((min_le_right ..).trans h.le),zero _ (.inl l),
        zero t (.inl (h.le.trans l))]
    rcases le_or_gt t R.last with k | k
    · rw [stopTime_eq ⟨h,k⟩]
    rw [stopTime,min_eq_left k.le,max_eq_right lr,zero _ (.inr r),zero t (.inr (r.trans k.le))]
  rw [variation_split,eq]
  exact le_antisymm (by simpa only [same] using stop_variation lr (Q.clipped R))
    (eVariationOn.mono _ (subset_univ _))

end Tube

end SquarePacking.WastedSpace.SharpWaste.Charging
