module

public import SquarePacking.SquareCovering.Sharp.ShortDiscard
public import SquarePacking.SquareCovering.Sharp.WindowResidual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Eligible short rows for the full phase of a covering -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L K e δ α τ T R : ℝ} {z : Point}


structure Eligible (t : Fin n → UnitSquare) (L δ R α e T : ℝ) (z : Point) : Prop where
  band : ‖vector t L δ z‖ ∈ Icc (3 * α * e) (T * e)
  magnitude : |‖vector t L δ z‖ - abs (signedTilt t L δ z)| ≤ 2 * α * e
  uniform : ∀ y ∈ rowSpan z.1 R, ‖vector t L δ (y, z.2) - vector t L δ z‖ ≤ α * e
  extended : ∀ y ∈ rowSpan z.1 (2 * (1 / e)), ‖vector t L δ (y, z.2) - vector t L δ z‖ ≤ α * e
  ordinary : z.2 ≠ 0 ∧ z.2 ≠ L
  separated : ¬ transverseTest t L e α z
  fit : ∃ b : ℂ, ‖b‖ = 1 ∧
    (∫ y in rowSpan z.1 R, sectionError (tracePhase t L .vertical z.2) b (signedTilt t L δ z) y) ≤
      (2 + 12 * Real.pi) * α * e * R ^ 2

private theorem lift_short (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (err : shortGap t L δ R α e z ≤ α * e * R ^ 2)
    (tr : traceCost t L R z ≤ α * e * R ^ 2) :
    ∃ b : ℂ, ‖b‖ = 1 ∧
      (∫ y in rowSpan z.1 R, sectionError (tracePhase t L .vertical z.2) b (signedTilt t L δ z) y) ≤
        (2 + 12 * Real.pi) * α * e * R ^ 2 := by
  let V := verticalCharacter (complete t L)
  let b := traceIntercept V (signedTilt t L δ) z
  let f := fun y => V (y, z.2)
  have nv (p) : ‖V p‖ = 1 := norm_axialPhase ..
  have nb : ‖b‖ = 1 := by simp [b, traceIntercept, nv]
  have mf : Measurable f := (measurable_vertical _).comp (measurable_id'.prodMk measurable_const)
  have ii : IntegrableOn (sectionError f b (signedTilt t L δ z)) (rowSpan z.1 R) :=
    integrableOn_sectionError mf (fun y => nv _) nb _ measure_Icc_lt_top.ne
  have ig : IntegrableOn (fun y => phaseGap t L .vertical (y, z.2)) (rowSpan z.1 R) := by
    apply (integrableOn_const (C := (1 + 2 * (localCount 1).toReal) + 1)
      measure_Icc_lt_top.ne).mono'
      ((gap_measurable ..).comp (measurable_id'.prodMk measurable_const)).aestronglyMeasurable
    exact ae_of_all _ fun y => (Real.norm_of_nonneg (norm_nonneg _)).trans_le
      (gap_bound c hl opt _ _)
  refine ⟨b, nb, ?_⟩
  apply le_trans (b := traceCost t L R z +
    ∫ y in rowSpan z.1 R, sectionError f b (signedTilt t L δ z) y)
  · unfold traceCost
    rw [← show rowSpan z.1 R = Icc (z.1 - R) (z.1 + R) from rfl, ← integral_add ig ii]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (ig.add ii)
      (ae_of_all _ fun y => norm_sub_le_norm_sub_add_norm_sub _ (f y) _)
  have aux : (∫ y in rowSpan z.1 R, sectionError f b (signedTilt t L δ z) y) -
      2 * R * (2 * Real.pi * R * (3 * α * e)) ≤ α * e * R ^ 2 :=
    (le_max_left _ _).trans err
  linarith only [aux, tr]

/-- A single discarded set works for all upper cutoffs T. The radius
R can grow more slowly than 1/e while the exceptional fraction still
tends to zero on the area scale of the high tilts. -/
theorem eligible_rows (ha : 0 < α) (ha' : α ≤ 1 / 4) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L δ e R : ℝ},
      Covers t (rect L L) → 0 ≤ L → n = number ⊤ L →
      0 < e → e ≤ 1 → 0 < δ → δ ≤ Real.pi / 8 → 0 < R → R ≤ 1 / e →
      ∃ S : Set Point, MeasurableSet S ∧
        volume S ≤ ENNReal.ofReal (C * (n - L ^ 2 : ℝ) / (R * e ^ 3)) ∧
        ∀ z ∈ box 0 L, z ∉ S → horizontalFlat (complete t L) 10 e α z →
        ∀ {T : ℝ}, (T + α) * e ≤ δ / 2 → (T + α) ^ 2 * e ≤ α →
        ‖vector t L δ z‖ ∈ Icc (3 * α * e) (T * e) → Eligible t L δ R α e T z := by
  obtain ⟨K, pk, control⟩ := mass_control
  obtain ⟨τ, pt, tol⟩ := tolerance ha
  let J := 144 * (kernelVariation * K) * (diskArea 12).toReal / α
  have nj : 0 ≤ J := by have := variation_nonneg; unfold J; positivity
  have nc : 0 ≤ centerCost K α τ := by
    have := weight_pos pk.le
    unfold centerCost massFactor
    positivity
  have ng : 0 ≤ gapAllowance K α := by
    have := shortFactor_nonneg pk.le α
    unfold gapAllowance
    positivity
  refine ⟨centerCost K α τ + J + gapAllowance K α + 8 / α, by positivity, ?_⟩
  intro n t L δ e R c hl opt he se hp hs pr sr
  have h := control hl c
  have ne : 0 ≤ (n - L ^ 2 : ℝ) := sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl)
  obtain ⟨A, ma, sa, ga⟩ := good_centers c hl pk.le h he se ha pt
  obtain ⟨B, mb, sb, gb⟩ := short_changes c hl pk.le h he hp hs ha
  obtain ⟨D, md, sd, gd⟩ := short_discard c hl pk.le hp hs he ha pr
  obtain ⟨P, mp, sp, gp⟩ := gap_discard c hl opt he ha pr
  let wall := {z : Point | ¬(z.2 ≠ 0 ∧ z.2 ≠ L)}
  have null : volume wall = 0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae
      (show ∀ᵐ y : ℝ ∂volume, y ≠ 0 ∧ y ≠ L from
        (volume.ae_ne (0 : ℝ)).and (volume.ae_ne L))
  have mW : MeasurableSet wall :=
    (((measurableSet_eq_fun measurable_snd measurable_const).compl).inter
    ((measurableSet_eq_fun measurable_snd measurable_const).compl)).compl
  refine ⟨(A ∪ B ∪ D ∪ P) ∪ wall, (((ma.union mb).union md).union mp).union mW, ?_, ?_⟩
  · apply (measure_union_le ..).trans
    rw [null, add_zero]
    apply (measure_union_le ..).trans
    apply (add_le_add ((measure_union_le ..).trans (add_le_add
      ((measure_union_le ..).trans (add_le_add sa sb)) sd)) sp).trans
    have den : R * e ^ 3 ≤ e ^ 2 :=
      (mul_le_mul_of_nonneg_right sr (by positivity : 0 ≤ e ^ 3)).trans_eq (by field_simp)
    have den' : R * e ^ 3 ≤ R * e :=
      mul_le_mul_of_nonneg_left (pow_le_of_le_one he.le se (by decide : (3 : ℕ) ≠ 0)) pr.le
    have major (U : ℝ) (nu : 0 ≤ U) := ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_left (mul_nonneg nu ne) (by positivity) den)
    apply (add_le_add (add_le_add (add_le_add (major _ nc) (major _ nj)) le_rfl)
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left
        (mul_nonneg (by positivity : 0 ≤ 8 / α) ne) (by positivity) den'))).trans_eq
    simp only [add_mul, add_div]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  intro z hz out flat T room tiny band
  simp only [mem_union, not_or] at out
  obtain ⟨⟨⟨⟨a, b⟩, d⟩, p⟩, ord⟩ := out
  have var := gb z b
  obtain ⟨mag, sep, fit⟩ := (ga z a).short_model tol c hl opt pk.le h he se hp hs
    ha ha' var flat room tiny band
  have sub : rowSpan z.1 R ⊆ rowSpan z.1 (2 * (1 / e)) :=
    Icc_subset_Icc (by linarith) (by linarith)
  exact ⟨band, mag, fun y hy => var y (sub hy), var, not_not.mp ord, sep,
    lift_short c hl opt (gd z hz d (fit pr sr)) (gp z p)⟩

end SquarePacking.SquareCovering.Sharp
