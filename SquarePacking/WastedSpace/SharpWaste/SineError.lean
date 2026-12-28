module

public import SquarePacking.WastedSpace.SharpWaste.BoxCover
public import SquarePacking.WastedSpace.SharpWaste.ColumnModel
public import SquarePacking.WastedSpace.SharpWaste.LocalGaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Averaged sine error on the comparison square

Clipping the signed angle moves it closer to any reference inside
the cap. Gaps and tile boundaries can be charged together.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

private theorem clip_shrinks {δ β : ℝ} (q : UnitSquare)
    (hq : q.inclination ≤ Real.pi / 8) (hb : |β| ≤ δ) :
    |signedCap δ q - β| ≤ |q.signedAngle - β| := by
  obtain ⟨lo, up⟩ := abs_le.mp hb
  rw [signedCap, ite_eq_left hq]
  rcases le_total q.signedAngle δ with h | h
  · rw [min_eq_left h]
    rcases le_total (-δ) q.signedAngle with a | a
    · rw [max_eq_right a]
    rw [max_eq_left a, abs_of_nonpos (sub_nonpos.mpr lo),
      abs_of_nonpos (sub_nonpos.mpr (a.trans lo))]
    linarith
  rw [min_eq_right h, max_eq_right (lo.trans up), abs_of_nonneg (sub_nonneg.mpr up),
    abs_of_nonneg (sub_nonneg.mpr (up.trans h))]
  linarith

theorem local_sine_error :
    ∃ B > (0 : ℝ), ∀ {ι : Type} (tile : ι → UnitSquare),
      (Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile) →
      ∀ (z : Point) {r R δ β e : ℝ}, r + 1 ≤ R → 0 < δ → δ ≤ Real.pi / 8 →
      |β| ≤ δ → 0 < e → e ≤ 1 →
      (∀ i, (box z r ∩ (tile i).closedTile).Nonempty → (tile i).inclination ≤ Real.pi / 8) →
      e * (∫ p in box z r, |Real.sin (signedField tile δ p) - Real.sin β|) ≤
        B * boxWaste tile z R + e * ∫ p in box z r, angleError tile β p := by
  obtain ⟨B, hb, localCap⟩ := exists_capField_error
  refine ⟨2 + B, by positivity, ?_⟩
  intro ι tile hd z r R δ β e sub hp hs hβ he he' small
  let G := signedField tile δ
  have cg : Continuous G := (contDiff_signedField tile hd hp).continuous
  have int : IntegrableOn (fun p => |Real.sin (G p) - Real.sin β|) (box z r) :=
    integrableOn_box (by fun_prop) _ _
  have ig : IntegrableOn ((gaps tile).indicator (fun _ => (2 : ℝ))) (box z r) :=
    (integrableOn_const (compact_box z r).measure_ne_top).indicator (measurable_gaps tile)
  have iw := (integrableOn_wasteAt tile z r).const_mul B
  have ia := (integrableOn_angleError hd β z r).1
  have cmp := setIntegral_mono_on int ((ig.add iw).add ia) (measurableSet_box z r)
  have step := cmp (fun p h => by
    change |Real.sin (G p) - Real.sin β| ≤ (gaps tile).indicator (fun _ => (2 : ℝ)) p +
      B * wasteAt tile p + angleError tile β p
    by_cases member : p ∈ gaps tile
    · rw [indicator_of_mem member]
      linarith [abs_sub (Real.sin (G p)) (Real.sin β), Real.abs_sin_le_one (G p),
        Real.abs_sin_le_one β, angleError_nonneg hd β p, mul_nonneg hb.le (wasteAt_nonneg tile p)]
    rw [indicator_of_notMem member, zero_add]
    obtain ⟨i, hi⟩ := mem_iUnion.mp (not_not.mp (show ¬p ∉ ⋃ i, (tile i).openTile from member))
    have hi' := (tile i).openTile_subset_closedTile hi
    rw [angleError_of_mem hd β hi]
    apply (Real.abs_sin_sub_sin_le _ _).trans
    apply (abs_sub_le _ (signedCap δ (tile i)) _).trans
    exact add_le_add ((Complex.abs_re_le_norm (capField tile δ p -
      capVector δ (tile i))).trans (localCap tile hd hp hs i p hi'))
      (clip_shrinks _ (small i ⟨p, h, hi'⟩) hβ))
  rw [integral_add' (ig.add iw) ia, integral_add' ig iw,
    setIntegral_indicator (measurable_gaps tile),
    setIntegral_const, smul_eq_mul, integral_const_mul] at step
  have w := mul_le_mul_of_nonneg_left (boxWaste_mono tile z (by linarith : r ≤ R)) hb.le
  unfold boxWaste at w
  have g := gap_area_le hd z sub
  apply (mul_le_mul_of_nonneg_left step he.le).trans
  rw [mul_add]
  apply add_le_add _ le_rfl
  apply (mul_le_of_le_one_left (add_nonneg (by positivity)
    (mul_nonneg hb.le (integral_nonneg (wasteAt_nonneg tile)))) he').trans
  unfold boxWaste at *
  linarith only [w, g]

end SquarePacking.WastedSpace.SharpWaste
