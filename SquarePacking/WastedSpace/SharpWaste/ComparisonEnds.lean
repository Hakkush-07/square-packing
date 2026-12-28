module

public import SquarePacking.WastedSpace.SharpWaste.SelectedCount
public import SquarePacking.WastedSpace.SharpWaste.ComparisonCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exterior and reset costs of the comparison field

The exterior buffer kills the untranslated signal and any split
interpolation contained there. For an internal end, even an
arbitrary interpolated value is controlled by the cap.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

open Restart

theorem exterior_mean {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L) (hl : 0 ≤ L)
    {δ : ℝ} (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    {v : Point → ℝ} {s : ℝ} (F : TransverseFlow v s) {t : ℝ} (out : t ≤ -1 ∨ L + 1 ≤ t)
    (a : ℝ) (w : ℝ → ℝ) (d M : ℝ) :
    wallMean F a w d M (signedField P.pinwheelCompletion δ) t = 0 := by
  let tile := P.pinwheelCompletion
  have hd := P.pinwheelCompletion_disjoint hl hl
  have zero (y : ℝ) : signedField tile δ (y, t) = 0 := by
    rcases out with left | right
    · exact congrArg Complex.re (empty_entry P hl hp hs .vertical left y).1
    change (∫ x, tileField tile (signedCap δ ∘ tile) x * angleKernel ((y, t) - x)) = 0
    apply integral_eq_zero_of_ae
    apply ae_of_all
    intro x
    by_cases hx : angleKernel ((y, t) - x) = 0
    · exact mul_eq_zero_of_right _ hx
    apply mul_eq_zero_of_left
    by_cases mem : ∃ i, x ∈ (tile i).openTile
    · obtain ⟨i, hi⟩ := mem
      rw [tileField_of_mem tile hd _ hi, Function.comp_apply]
      have hz : (tile i).inclination = 0 := by
        by_contra hn
        have box := P.pinwheelCompletion_tilted i hn hi
        let c := Complex.equivRealProdCLM.symm
        have near : dist (c x) (c (y, t)) < 1 / 200 := angleKernel_support _ hx
        rw [dist_eq_norm] at near
        have hy := (Complex.abs_im_le_norm _).trans_lt near
        change |x.2 - t| < 1 / 200 at hy
        linarith [(abs_lt.mp hy).1, box.2.2]
      rw [signedCap_eq hs (hz.trans_le hp.le)]
      exact abs_eq_zero.mp ((tile i).abs_signedAngle.trans hz)
    exact tileField_of_outside tile _ (not_exists.mp mem)
  change weightedMean w d M (fun x => signedField tile δ (F.position t a + x, t)) = 0
  simp only [weightedMean, zero, mul_zero, integral_zero, zero_div]

theorem exterior_end {K : ℝ} (hk : 0 ≤ K) (σ τ : ℝ) {L : ℝ → ℝ}
    {l r : ℝ} (hl : L l = 0) (hr : L r = 0) (t : ℝ) :
    comparison K σ τ (interpolate (fun y => |L y - σ|) l r t) = 0 := by
  have h : interpolate (fun y => |L y - σ|) l r t = |0 - σ| := by
    simp only [interpolate, hl, hr]
    ring
  rw [h]
  exact le_antisymm ((comparison_upper ..).trans_eq abs_zero) (comparison_cap hk ..).1

theorem comparison_resets {D : System} {ps : List Piece} {es : List Event}
    {s a b : ℝ} (start : fresh D s a b ps) (st : s ≤ D.finish) (run : Schedule D s ps es)
    {K e N : ℝ} (hk : 0 ≤ K) (he : 0 < e) (hn : 0 < N) (budget : D.B = N * (e * D.U))
    (time slope floorVal profile : Event → Piece → ℝ)
    (active : ∀ ev ∈ es, ∀ p ∈ ev.ends, live D (time ev p) p) :
    loss es (fun ev p => comparison (2 * K * e) (slope ev p) (floorVal ev p) (profile ev p) *
      width D (time ev p) p.left p.right) ≤ 25 * K * D.cost a b s D.finish / N := by
  apply reset_loss start st run hk he hn budget
  intro ev hev p hp
  have alive := active ev hev p hp
  refine ⟨_, alive, mul_le_mul_of_nonneg_right (min_le_left ..) ?_⟩
  exact (sub_nonneg.mpr ((D.wall _).monotone alive.1.le))

end SquarePacking.WastedSpace.SharpWaste
