module

public import SquarePacking.WastedSpace.SharpWaste.Eligible
public import SquarePacking.WastedSpace.SharpWaste.PackingWindow
public import SquarePacking.WastedSpace.SharpWaste.SlabFlow
public import SquarePacking.WastedSpace.SharpWaste.SlopeFit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Eligible anchors on physical sections

Any interval shorter than the trace radius and containing the
center inherits the phase fit, an upper tilt budget, and a lower
bound on its signed component.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

variable {ι : Type} {tile : ι → UnitSquare} {δ R α e a b T : ℝ} {z : Point}

theorem ShortFit.component (fit : ShortFit tile δ R α e z)
    {x : ℝ} (hx : x ∈ rowSpan z.1 R) :
    |signedField tile δ (x, z.2) - signedField tile δ z| ≤ α * e :=
  (Complex.abs_re_le_norm (_ - _)).trans (fit.2.1 x hx)

theorem ShortFit.anchor (fit : ShortFit tile δ R α e z)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (hz : z.1 ∈ Icc a b) (short : b - a ≤ R)
    (hi : ‖capField tile δ z‖ ≤ T * e) :
    let s := signedField tile δ z
    |s| ≤ T * e ∧
    anchorTilt tile δ .vertical a b z.2 ≤ (b - a) * ((T + α) * e) ∧
    (∀ x ∈ Icc a b, ‖capField tile δ z‖ - 3 * α * e ≤ |signedField tile δ (x, z.2)|) ∧
    ∃ c : ℂ, ‖c‖ = 1 ∧ (∫ x in Icc a b, sectionError (rowCharacter tile z.2) c s x) ≤
      (1 + 12 * Real.pi) * α * e * R ^ 2 := by
  intro s
  have sub : Icc a b ⊆ rowSpan z.1 R := fun x hx =>
    ⟨by linarith [hz.2, hx.1], by linarith [hz.1, hx.2]⟩
  refine ⟨(Complex.abs_re_le_norm _).trans hi, ?_, ?_, ?_⟩
  · have c := (field_regular hd hp hs).1
    have ci : Continuous (fun x => ‖capField tile δ (x, z.2)‖) :=
      (c.comp (continuous_id'.prodMk continuous_const)).norm
    refine (setIntegral_mono_on ci.integrableOn_Icc
      (integrableOn_const (C := (T + α) * e) measure_Icc_lt_top.ne) measurableSet_Icc
      (fun x hx => ?_)).trans_eq ?_
    · linarith [norm_sub_norm_le (capField tile δ (x, z.2)) (capField tile δ z),
        fit.2.1 x (sub hx)]
    rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr (hz.1.trans hz.2)),
      smul_eq_mul]
  · intro x hx
    linarith [(abs_le.mp fit.1).2,
      (abs_le.mp (abs_abs_sub_abs_le_abs_sub _ _ |>.trans (fit.component (sub hx)))).1]
  obtain ⟨c, hc, cost⟩ := fit.2.2
  exact ⟨c, hc, (setIntegral_mono_set (integrableOn_sectionError
    (measurable_rowCharacter hd z.2) (norm_rowCharacter tile z.2) hc s measure_Icc_lt_top.ne)
    (ae_of_all _ fun _ => norm_nonneg _) (Filter.Eventually.of_forall sub)).trans cost⟩

end SquarePacking.WastedSpace.SharpWaste
