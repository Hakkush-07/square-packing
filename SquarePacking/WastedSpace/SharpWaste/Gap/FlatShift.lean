module

public import SquarePacking.WastedSpace.SharpWaste.Gap.BoxFraction
public import SquarePacking.WastedSpace.SharpWaste.PackingRows
public import SquarePacking.WastedSpace.SharpWaste.ShiftResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparing two horizontal characters at a fixed physical displacement -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

variable {ι : Type*} {tile : ι → UnitSquare}
    {M e α δ ε : ℝ} {z d : Point} {Q : Set Point}

def failedShift (tile : ι → UnitSquare) (Q : Set Point) (d : Point) (ε : ℝ) :=
  Q ∩ {p | ε < ‖horizontalCharacter tile p - horizontalCharacter tile (p + d)‖}

theorem measurable_failedShift
    (dis : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (mq : MeasurableSet Q) (d : Point) (ε : ℝ) :
    MeasurableSet (failedShift tile Q d ε) := by
  have m : Measurable (horizontalCharacter tile) := measurable_character dis .horizontal
  exact mq.inter (measurableSet_lt measurable_const
    (m.sub (m.comp (measurable_id'.add_const d))).norm)

private theorem shift_fraction
    (dis : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (mq : MeasurableSet Q) (flat : horizontalFlat tile M e α z)
    (pm : 0 < M) (pe : 0 < e) (tol : 0 < ε) (small : α ≤ 2 * ε * δ)
    (shift : d ∈ box 0 (M / e)) :
    volume.real (box z (M / e) ∩ failedShift tile Q d ε) ≤ δ * (2 * (M / e)) ^ 2 := by
  let r := M / e
  let R := 10 * M / e
  have pr : 0 < r := by unfold r; positivity
  have big : R = 10 * r := by unfold R r; ring
  have inside : z + d ∈ box z (R - r) := by
    have sub : d ∈ box 0 (R - r) := box_mono _ (show r ≤ R - r by linarith) shift
    simpa [mem_box_iff] using sub
  obtain ⟨b,fit⟩ := flat
  let g := fun p => ‖horizontalCharacter tile p - b‖
  have nn : ∀ p, 0 ≤ g p := fun _ => norm_nonneg _
  have int : ∀ w s, IntegrableOn g (box w s) := fun w s =>
    integrableOn_horizontal_distance dis w s b
  obtain ⟨id,ld⟩ := shift_integral nn int inside
  have left := setIntegral_mono_set (int z R) (ae_of_all _ nn)
    (Filter.Eventually.of_forall (box_mono z (show r ≤ R by linarith)))
  let S := failedShift tile Q d ε
  have ms : MeasurableSet S := measurable_failedShift dis mq d ε
  have pay : (∫ p in box z r, S.indicator (fun _ => ε) p) ≤
      ∫ p in box z r, g p + g (p + d) := by
    apply integral_mono_of_nonneg (ae_of_all _ (indicator_nonneg fun _ _ => tol.le))
      ((int z r).add id)
    apply ae_of_all
    intro p
    simp only [Pi.add_apply]
    by_cases h : p ∈ S
    · rw [indicator_of_mem h]
      exact h.2.le.trans ((norm_sub_le_norm_sub_add_norm_sub _ b _).trans_eq
        (by rw [norm_sub_rev b]))
    rw [indicator_of_notMem h]
    exact add_nonneg (nn _) (nn _)
  rw [setIntegral_indicator ms,setIntegral_const,smul_eq_mul,integral_add (int z r) id] at pay
  have fit' : (∫ p in box z R, g p) ≤ α * r ^ 2 := by
    rw [show α * r ^ 2 = α * M ^ 2 / e ^ 2 by unfold r; ring,le_div_iff₀ (by positivity),
      mul_comm]
    exact fit
  apply le_of_mul_le_mul_right _ tol
  apply (pay.trans (add_le_add (left.trans fit') (ld.trans fit'))).trans
  change _ ≤ δ * (2 * r) ^ 2 * ε
  linarith only [mul_le_mul_of_nonneg_right small (sq_nonneg r)]

/-- No regularity of the selected local constants is required. -/
theorem horizontal_shift
    (dis : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    {D E : Set Point} (mq : MeasurableSet Q) (fq : volume Q ≠ ∞)
    (md : MeasurableSet D) (fd : volume D ≠ ∞)
    (me : MeasurableSet E) (fe : volume E ≠ ∞)
    (pm : 0 < M) (pe : 0 < e) (tol : 0 < ε) (nd : 0 ≤ δ) (small : α ≤ 2 * ε * δ)
    (shift : d ∈ box 0 (M / e)) (cover : ∀ p ∈ Q, box p (M / e) ⊆ D)
    (flat : ∀ z ∈ D, z ∉ E → horizontalFlat tile M e α z) :
    volume.real (failedShift tile Q d ε) ≤ δ * volume.real D + volume.real E :=
  box_fraction (measurable_failedShift dis mq d ε) (measure_ne_top_of_subset inter_subset_left fq)
    md fd me fe (div_pos pm pe) nd (fun p hp => cover p hp.1)
    (fun z hz ok => shift_fraction dis mq (flat z hz ok) pm pe tol small shift)

end SquarePacking.WastedSpace.SharpWaste.Gap
