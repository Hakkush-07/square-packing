module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Accounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Peaks paid by the low and high variation

Splitting at a sample requires zero excess over the threshold at
the ends of a span. The interpolated profile itself can be nonzero.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

variable {x l r μ A : ℝ}

theorem peak_bound {f : ℝ → ℝ} (hx : x ∈ Icc l r) (left : f l = 0) (right : f r = 0) :
    ENNReal.ofReal (2 * f x) ≤ eVariationOn f (Icc l r) := by
  have a := eVariationOn.edist_le f (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1)
  have b := eVariationOn.edist_le f (left_mem_Icc.mpr hx.2) (right_mem_Icc.mpr hx.2)
  rw [edist_dist,Real.dist_eq,left,zero_sub,abs_neg] at a
  rw [edist_dist,Real.dist_eq,right,sub_zero] at b
  have s := eVariationOn.Icc_add_Icc f hx.1 hx.2 (mem_univ _)
  simp only [univ_inter] at s
  rw [← s,two_mul]
  have le := ENNReal.ofReal_le_ofReal (le_abs_self (f x))
  exact (ENNReal.ofReal_add_le ..).trans (add_le_add (le.trans a) (le.trans b))

variable {ι : Type} {tile : ι → UnitSquare} {δ : ℝ} {Q : Tube tile δ} {R : Work}

theorem peak_on_span (hx : x ∈ Icc l r)
    (left : Q.clipped R l ≤ μ) (right : Q.clipped R r ≤ μ) :
    ENNReal.ofReal (2 * (patched R.centers Q.discrepancy x - (μ + Q.floor / Q.M))) ≤
      eVariationOn (fun t => cut μ (Q.clipped R t)) (Icc l r) := by
  have k := peak_bound (f := fun t => cut μ (Q.clipped R t)) hx
    (max_eq_right (sub_nonpos.mpr left)) (max_eq_right (sub_nonpos.mpr right))
  apply le_trans _ k
  apply ENNReal.ofReal_le_ofReal
  have u : patched R.centers Q.discrepancy x - Q.floor / Q.M ≤ Q.clipped R x :=
    le_max_left ..
  linarith only [u,show Q.clipped R x - μ ≤ cut μ (Q.clipped R x) from le_max_left ..]

theorem cap_of_low {n : ℕ} {L : ℝ} {P : Packing (Fin n) L L}
    {Q : Tube P.pinwheelCompletion δ} (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (b : Q.Basic) (s : Q.slope = 0) (nu : 0 ≤ μ) (lt : A < μ)
    (paid : eVariationOn (fun t => min (Q.clipped R t) μ) univ ≤ ENNReal.ofReal (2 * A))
    (na : 0 ≤ A) (t : ℝ) :
    patched R.centers Q.discrepancy t ≤ A + Q.floor / Q.M := by
  let l := min t (-2)
  let r := max t (L + 2)
  have zero (x : ℝ) (out : x ≤ -2 ∨ L + 2 ≤ x) : min (Q.clipped R x) μ = 0 := by
    rw [Tube.clipped,Tube.patched_zero hl hp hs out,s,sub_zero,abs_zero,cut,
      max_eq_right (sub_nonpos.mpr (div_nonneg b.floor b.weight.pos.le)),min_eq_left nu]
  have k := peak_bound (f := fun t => min (Q.clipped R t) μ)
    (show t ∈ Icc l r from ⟨min_le_left ..,le_max_left ..⟩)
    (zero l (.inl (min_le_right ..))) (zero r (.inr (le_max_right ..)))
  have w := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2 * A)).mp
    (k.trans ((eVariationOn.mono _ (subset_univ _)).trans paid))
  have le : min (Q.clipped R t) μ ≤ A := by linarith
  have m := (min_le_iff.mp le).resolve_right (not_le.mpr lt)
  exact sub_le_iff_le_add.mp ((le_max_left _ _).trans m)

end SquarePacking.WastedSpace.SharpWaste.Spans
