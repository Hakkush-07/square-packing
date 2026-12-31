module

public import SquarePacking.SquareCovering.Sharp.Reference
import Mathlib.Tactic.Linarith

/-! # First and second moments counted on whole tiles, including overlaps -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ K s l r : ℝ}
  {d : TransportDirection} {H : ℝ} {p : Point} {i : Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))}
  {z : Point}

theorem sum_whole (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (s : Finset (Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ)))) (U : Set Point)
    (inside : ∀ i ∈ s, (complete t L i).closedTile ⊆ U)
    {w : Point → ℝ} (iw : IntegrableOn w U) (nw : ∀ p, 0 ≤ w p)
    (b : (Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))) → ℝ)
    (pay : ∀ i ∈ s, ∀ x ∈ (complete t L i).closedTile, b i ≤ w x) :
    ∑ i ∈ s, b i ≤ (localCount 1).toReal * ∫ p in U, w p := by
  classical
  let g (i) := (complete t L i).closedTile.indicator (fun _ => b i)
  have ig (i) (_ : i ∈ s) : IntegrableOn (g i) U := by
    apply Integrable.integrableOn
    exact (integrableOn_const
      (complete t L i).isCompact_closedTile.measure_ne_top).integrable_indicator
      (complete t L i).isClosed_closedTile.measurableSet
  have eq (i) (hi : i ∈ s) : b i = ∫ p in U, g i p := by
    unfold g
    rw [setIntegral_indicator (complete t L i).isClosed_closedTile.measurableSet,
      inter_eq_self_of_subset_right (inside _ hi), setIntegral_const, measureReal_def,
      UnitSquare.volume_closedTile, ENNReal.toReal_one, one_smul]
  rw [Finset.sum_congr rfl eq, ← integral_finsetSum s ig, ← integral_const_mul]
  apply integral_mono (integrable_finsetSum _ ig) (iw.const_mul _)
  intro p
  obtain ⟨a, card, mem⟩ := incident c hl opt p
  let h := s.filter fun i => p ∈ (complete t L i).closedTile
  have sub : h ⊆ a := fun i hi => (mem i).mpr (Finset.mem_filter.mp hi).2
  have bound : (h.card : ℝ) ≤ (localCount 1).toReal := by
    simpa using ENNReal.toReal_mono (localCount_ne_top _)
      ((Nat.cast_le.mpr (Finset.card_le_card sub)).trans card)
  change (∑ i ∈ s, g i p) ≤ _
  rw [← Finset.sum_subset (show h ⊆ s from Finset.filter_subset _ _) (fun i hi hn =>
    indicator_of_notMem (fun hit => hn (Finset.mem_filter.mpr ⟨hi, hit⟩)) _)]
  have one (i) (hi : i ∈ h) : g i p ≤ w p := by
    obtain ⟨a, b⟩ := Finset.mem_filter.mp hi
    unfold g
    rw [indicator_of_mem b]
    exact pay i a p b
  apply (Finset.sum_le_sum one).trans
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right bound (nw p)

private theorem deviation {a b f w e : ℝ} (ha : |a| ≤ 1) (hf : |f| ≤ 1) (he : 0 ≤ e)
    (approx : |f - a| ≤ w) :
    e * |a - b| + (a - b) ^ 2 ≤ (e + 4) * w + e * |f - b| + 2 * (f - b) ^ 2 := by
  rw [abs_sub_comm] at approx
  have l := (abs_sub_le a f b).trans (add_le_add approx le_rfl)
  have m : |a - f| ≤ 2 := by linarith [(abs_sub a f)]
  have s := mul_le_mul m approx (abs_nonneg _) (by norm_num)
  rw [← sq, sq_abs] at s
  linarith only [mul_le_mul_of_nonneg_left l he, s, sq_nonneg (a - f - (f - b))]

/-- Appendix A1 on a finite list. The list may include every completed
tile meeting an inner square, with no tie breaking on intersections. -/
theorem tile_moments (c : Covers t (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hk : 0 ≤ K) (h : Control t L (fun p => K * density t L 12 p))
    (hr : 0 < r) {e : ℝ} (he : 0 ≤ e)
    (s : Finset (Fin n ⊕ (ExteriorQuadrant × (ℕ × ℕ))))
    (inside : ∀ i ∈ s, (complete t L i).closedTile ⊆ box z r)
    (small : ∀ i ∈ s, (complete t L i).inclination ≤ Real.pi / 8) :
    let β := boxMean z r (reference t L)
    let W := ∫ p in box z r, boxCost t L K p
    (∑ i ∈ s, (e * |(complete t L i).signedAngle - β| +
        ((complete t L i).signedAngle - β) ^ 2)) ≤
      (localCount 1).toReal * ((e + 4 + 4 * e * r) * W + 8 * W ^ 2) := by
  intro β W
  let f := reference t L
  let w := boxCost t L K
  have cf := reference_smooth t L
  have iw := integrableOn_box (cost_continuous t L K) z r
  have nw := cost_nonneg t L hk
  have g : Continuous (fun p => f p - β) := cf.continuous.sub continuous_const
  have j := integrableOn_box g.abs z r
  have k := integrableOn_box (g.pow 2) z r
  let q := fun p => (e + 4) * w p + e * |f p - β| + 2 * (f p - β) ^ 2
  have iq : IntegrableOn q (box z r) :=
    ((iw.const_mul _).add (j.const_mul _)).add (k.const_mul _)
  have nq (p) : 0 ≤ q p := add_nonneg (add_nonneg (mul_nonneg (by positivity) (nw p))
    (by positivity)) (by positivity)
  apply le_trans (sum_whole c hl opt s _ inside iq nq _ ?_)
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    have v : boxVariation z r f ≤ 2 * W := boxVariation_le cf iw fun p _ =>
      (angle_fields c hl h p).2.1
    have v₂ := pow_le_pow_left₀ (boxVariation_nonneg z r f) v 2
    obtain ⟨a, b⟩ := box_poincare z hr cf
    unfold q
    have i₁ : IntegrableOn (fun p => (e + 4) * w p + e * |f p - β|) (box z r) :=
      (iw.const_mul _).add (j.const_mul _)
    have i₂ : IntegrableOn (fun p => 2 * (f p - β) ^ 2) (box z r) := k.const_mul _
    rw [integral_add i₁ i₂]
    unfold w
    rw [integral_add (iw.const_mul _) (j.const_mul _)]
    simp only [integral_const_mul]
    change (e + 4) * W + e * (∫ p in box z r, |reference t L p - boxMean z r (reference t L)|) +
      2 * (∫ p in box z r, (reference t L p - boxMean z r (reference t L)) ^ 2) ≤ _
    unfold f at v v₂
    linarith only [mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left v
      (by positivity : 0 ≤ 2 * r))) he, b, v₂]
  intro i hi p hit
  have bound : |reference t L p| ≤ 1 :=
    (average_bound t L (abs_signedCap_le (by positivity : 0 ≤ Real.pi / 8)) p).trans
      (by linarith [Real.pi_le_four])
  exact deviation ((complete t L i).abs_signedAngle.trans_le (inclination_le_one _)) bound he
    (((angle_fields c hl h p).2.2 i hit).2 (small i hi))

end SquarePacking.SquareCovering.Sharp
