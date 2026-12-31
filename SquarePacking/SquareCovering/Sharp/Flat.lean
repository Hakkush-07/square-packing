module

public import SquarePacking.SquareCovering.Sharp.Entry
import Mathlib.Tactic.Linarith

/-! # Flatness on a box from a controlled label neighborhood -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s r H R S B : ℝ}
  {d : TransportDirection} {v : Point → ℝ} {F : TransverseFlow v s} {D : ℝ → ℝ}

def sourceFactor (K : ℝ) := 72 * kernelVariation * K

theorem sourceFactor_nonneg (hk : 0 ≤ K) : 0 ≤ sourceFactor K :=
  mul_nonneg (mul_nonneg (by norm_num) variation_nonneg) hk

variable {F : TransverseFlow (d.sectionVelocity (speed t L δ)) s}

theorem source_local (c : Covers t (rect L L)) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (h : Control t L (fun p => K * density t L 12 p))
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (ph : 0 < H) (hh : H ≤ slopeCutoffAngle)
    (budget : TransportBound t L δ H d F r D)
    {a b x y u t' : ℝ} (hy : y ∈ Icc a b) (hx : x ∈ Icc a b)
    (ht : t' ∈ Icc s r) (hu : u ∈ Icc s r) (dt : |t' - u| ≤ R)
    (charge : (∫ y in Icc a b, D y) ≤ B) :
    let q := fun u => sourceIntegral F u (source t L δ H d)
    |q t' y - q u x| ≤ sourceFactor K * H * B + R * (4 * H ^ 2) := by
  intro q
  have sh : H ≤ 1 := by unfold slopeCutoffAngle at hh; linarith [Real.pi_le_four]
  have cv := (flow c hl h hp hs d).1
  have anchor : s ∈ Icc s r := ⟨le_rfl, ht.1.trans ht.2⟩
  have im := (label_integral c hl F cv d 12 anchor.2).2.1
  have pair {j k : ℝ} (hj : j ∈ Icc a b) (hk' : k ∈ Icc a b) (jk : j ≤ k) :
      |q t' k - q t' j| ≤ sourceFactor K * H * B := by
    apply (source_variation c hl hk h hp hs ph.le hh F jk anchor ht).trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sourceFactor_nonneg hk) ph.le)
    exact (integral_mono im.integrableOn budget.integrable.integrableOn budget.mass).trans
      ((setIntegral_mono_set budget.integrable.integrableOn (ae_of_all _ budget.nonneg)
        (Filter.Eventually.of_forall (Icc_subset_Icc hj.1 hk'.2))).trans charge)
  apply (abs_sub_le _ (q t' x) _).trans
  apply add_le_add
  · rcases le_total x y with le | le
    · exact pair hx hy le
    · rw [abs_sub_comm]; exact pair hy hx le
  · apply le_trans _ (mul_le_mul_of_nonneg_right dt (show 0 ≤ 4 * H ^ 2 by positivity))
    apply source_time F (source_continuous t L hp hs ph.le sh d) ht hu
    intro v _
    have hb := source_bounds t L δ ph.le sh d (F.position v x, v)
    rw [abs_of_nonneg hb.1]
    linarith [hb.2, sq_nonneg H]

theorem flat_box (c : Covers t (rect L L)) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (h : Control t L (fun p => K * density t L 12 p))
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (ph : 0 < H) (hh : H ≤ slopeCutoffAngle)
    (budget : TransportBound t L δ H d F r D)
    (entry : ∀ y ∈ Icc 0 L, D y ≤ H → fullPhase d (complete t L) (y, s) = 1)
    {x a u : ℝ} (ps : 0 < S) (pr : 0 < R)
    (inside : Icc (x - S) (x + S) ⊆ Icc 0 L) (times : Icc (u - R) (u + R) ⊆ Icc s r)
    (charge : (∫ y in Icc (x - S) (x + S), D y) ≤ B)
    (travel : ∀ t' ∈ Icc (u - R) (u + R), |F.position t' x - a| + R + B ≤ S) :
    ∃ b : ℂ, ‖b‖ = 1 ∧ (∫ p in box (a, u) R, clipped t L d b p) ≤
      flatError (sourceFactor K) R H B := by
  have cv := (flow c hl h hp hs d).1
  have sh : H ≤ 1 := by unfold slopeCutoffAngle at hh; linarith [Real.pi_le_four]
  let Q := sourceIntegral F u (source t L δ H d) x
  let b := gridPhase (-Q)
  let f := clipped t L d b
  let C := sourceFactor K
  have nc : 0 ≤ C := sourceFactor_nonneg hk
  let ε := H + 2 * Real.pi * (C * H * B + R * (4 * H ^ 2))
  let I := Icc (a - R) (a + R)
  let J := Icc (u - R) (u + R)
  have cap (p) : f p ∈ Icc 0 2 := clipped_bound ..
  have mf : Measurable f := measurable_clipped ..
  have inf : IntegrableOn f (box (a, u) R) := by
    apply (integrableOn_const (C := (2 : ℝ)) (compact_box _ _).measure_lt_top.ne).mono'
      mf.aestronglyMeasurable
    exact ae_of_all _ fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (cap p).1]; exact (cap p).2
  have prod : (volume : Measure Point).restrict (box (a, u) R) =
      (volume.restrict I).prod (volume.restrict J) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]; rfl
  rw [IntegrableOn, prod] at inf
  have nb := (integral_nonneg (μ := volume.restrict _) budget.nonneg).trans charge
  have ne : 0 ≤ ε := by unfold ε; positivity
  refine ⟨b, norm_gridPhase _, ?_⟩
  change (∫ p in box (a, u) R, f p) ≤ 2 * R * (4 / H * B + 2 * R * ε)
  rw [prod, integral_prod_symm _ inf]
  have ic : IntegrableOn (fun _ => 4 / H * B + 2 * R * ε) J :=
    integrableOn_const measure_Icc_lt_top.ne
  apply le_trans _ (show (∫ _ in J, 4 / H * B + 2 * R * ε) = _ by
    rw [setIntegral_const, smul_eq_mul, show volume.real J = 2 * R from length_side _ pr.le]).le
  apply setIntegral_mono_on inf.integral_prod_right ic measurableSet_Icc
  intro t' ht
  have time := times ht
  have covers := budget.covers cv time ps ((add_le_add le_rfl charge).trans (travel t' ht))
  apply (clipped_section F cv budget.integrable budget.nonneg pr.le ph
    sh ne (fun y => budget.jac y t' time) covers
    (g := fun w => f (w, t')) (mf.comp (measurable_id'.prodMk measurable_const))
    (fun w => cap (w, t')) ?_).trans
  · exact add_le_add (mul_le_mul_of_nonneg_left charge (by positivity)) le_rfl
  intro y hy dy
  have cost := (budget.phase y dy s ⟨le_rfl, time.1.trans time.2⟩ t' time).trans dy
  simp only [tracked, TransverseFlow.sectionPath, F.initial, entry y (inside hy) dy,
    sourceIntegral, intervalIntegral.integral_same, gridPhase_zero, one_mul] at cost
  apply (min_le_right ..).trans
  apply (chord_from_source (Q := Q) cost).trans
  have dt : |t' - u| ≤ R := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have du : u ∈ J := ⟨by linarith, by linarith⟩
  have cx : x ∈ Icc (x - S) (x + S) := ⟨by linarith, by linarith⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (source_local c hl hk h hp hs ph hh budget hy cx time (times du) dt charge) (by positivity))

end SquarePacking.SquareCovering.Sharp
