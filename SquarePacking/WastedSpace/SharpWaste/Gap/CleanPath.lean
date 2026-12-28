module

public import SquarePacking.WastedSpace.SharpWaste.Gap.CleanBits
import Mathlib.Tactic.Linarith

/-! # A change of the high bit requires a positive time in the exceptional region -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open scoped Interval

/-- If the bad part of an interval has length less than half, every
clean pair can be joined by clean steps of length at most one. -/
private theorem constant_on_clean {S : Set ℝ} {f : ℝ → ℝ}
    (small : volume S < ENNReal.ofReal (1 / 2))
    {I : Set ℝ} (convex : OrdConnected I)
    (close : ∀ x ∈ I, x ∉ S → ∀ y ∈ I, y ∉ S → |y - x| ≤ 1 → f y = f x)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (ca : a ∉ S) (cb : b ∉ S) (ab : a ≤ b) :
    f b = f a := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * (b - a))
  induction n generalizing b with
  | zero => simp only [Nat.cast_zero] at hn; linarith
  | succ n ih =>
    by_cases short : b - a ≤ 1
    · exact close _ ha ca _ hb cb (by rw [abs_of_nonneg (sub_nonneg.mpr ab)]; exact short)
    have mid : ∃ x ∈ Icc (b - 1) (b - 1/2), x ∉ S := by
      by_contra! none
      have h := (measure_mono (show Icc (b - 1) (b - 1/2) ⊆ S from fun x => none x)).trans_lt small
      rw [Real.volume_Icc,show b - 1/2 - (b - 1) = 1/2 by ring] at h
      exact lt_irrefl _ h
    obtain ⟨x,hx,cx⟩ := mid
    have ax : a ≤ x := by linarith [hx.1]
    have ix := convex.out ha hb (show x ∈ Icc a b from ⟨ax,by linarith [hx.2]⟩)
    have bx : |b - x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩
    exact (close _ ix cx _ hb cb bx).trans
      (ih ix cx ax (by push_cast at hn; linarith [hx.2]))

theorem clean_path {S : Set ℝ} {f : ℝ → ℝ} {a b t : ℝ}
    (close : ∀ x ∉ S, ∀ y ∉ S, |y - x| ≤ 1 → f y = f x)
    (small : volume (S ∩ uIcc a b) < ENNReal.ofReal (1 / 2))
    (ca : a ∉ S) (ht : t ∈ uIcc a b) (ct : t ∉ S) : f t = f a := by
  have conv : OrdConnected (uIcc a b) := inferInstance
  have step := fun x (hx : x ∈ uIcc a b) (cx : x ∉ S ∩ uIcc a b)
      y (hy : y ∈ uIcc a b) (cy : y ∉ S ∩ uIcc a b) =>
    close x (fun h => cx ⟨h,hx⟩) y (fun h => cy ⟨h,hy⟩)
  rcases le_total a t with at'|ta
  · exact constant_on_clean small conv step left_mem_uIcc ht (fun h => ca h.1) (fun h => ct h.1) at'
  exact (constant_on_clean small conv step ht left_mem_uIcc
    (fun h => ct h.1) (fun h => ca h.1) ta).symm

end SquarePacking.WastedSpace.SharpWaste.Gap
