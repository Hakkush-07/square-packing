/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
Modified for Square Packing: updated Real.eNorm lemma names for Mathlib 4.36.
-/
module

public import CenteredMaximal.Recursive.Local
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Assembling a finite pattern with recursive background

A cell with at least unit mass can host a copy of a nearly optimal patch.
A marked cell has a larger witness certified using only the total masses
of whole cells. It stays successful regardless of the redistribution
inside those cells.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric
open scoped ENNReal

namespace CenteredMaximal.Recursive

/-- The half-open square with integer lower left corner and side length one. -/
def unitCell (i : ℤ × ℤ) : Set Plane :=
  square ![(i.1 : ℝ), (i.2 : ℝ)] 1

private theorem mem_unitCell {i : ℤ × ℤ} {x : Plane} :
    x ∈ unitCell i ↔
      ((i.1 : ℝ) ≤ x 0 ∧ x 0 < (i.1 : ℝ) + 1) ∧
      ((i.2 : ℝ) ≤ x 1 ∧ x 1 < (i.2 : ℝ) + 1) := by
  simp [unitCell, square, Fin.forall_fin_two]

private theorem unitCell_disjoint {i j : ℤ × ℤ} (hne : i ≠ j) :
    Disjoint (unitCell i) (unitCell j) := by
  refine Set.disjoint_left.2 fun x hx hy ↦ hne ?_
  obtain ⟨⟨hx₁, hx₂⟩, hx₃, hx₄⟩ := mem_unitCell.1 hx
  obtain ⟨⟨hy₁, hy₂⟩, hy₃, hy₄⟩ := mem_unitCell.1 hy
  refine Prod.ext (Int.pairwise_one_le_dist.eq ?_) (Int.pairwise_one_le_dist.eq ?_) <;>
    refine not_le.2 <| (Int.dist_eq _ _).trans_lt <| abs_sub_lt_iff.2 ⟨?_, ?_⟩ <;> linarith

private theorem unitCell_subset {L : ℤ} {i : ℤ × ℤ}
    (hi : 0 ≤ i.1 ∧ i.1 < L ∧ 0 ≤ i.2 ∧ i.2 < L) :
    unitCell i ⊆ square 0 (L : ℝ) := by
  intro x hx
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := mem_unitCell.1 hx
  have h₅ : (i.1 : ℝ) + 1 ≤ L := by exact_mod_cast hi.2.1
  have h₆ : (i.2 : ℝ) + 1 ≤ L := by exact_mod_cast hi.2.2.2
  refine Set.mem_univ_pi.2 <| Fin.forall_fin_two.2 ?_
  simp only [Set.mem_Ico, Pi.zero_apply, zero_add]
  exact ⟨⟨le_trans (by exact_mod_cast hi.1) h₁, h₂.trans_le h₅⟩,
    le_trans (by exact_mod_cast hi.2.2.1) h₃, h₄.trans_le h₆⟩

private theorem unitCell_subset_ball {r : ℤ} {i j : ℤ × ℤ} {x : Plane}
    (hx : x ∈ unitCell i)
    (h : i.1 + 1 - r ≤ j.1 ∧ j.1 + 1 ≤ i.1 + r ∧ i.2 + 1 - r ≤ j.2 ∧ j.2 + 1 ≤ i.2 + r) :
    unitCell j ⊆ closedBall x (r : ℝ) := by
  intro y hy
  have h₁ : (i.1 : ℝ) + 1 - r ≤ j.1 := by exact_mod_cast h.1
  have h₂ : (j.1 : ℝ) + 1 ≤ i.1 + (r : ℝ) := by exact_mod_cast h.2.1
  have h₃ : (i.2 : ℝ) + 1 - r ≤ j.2 := by exact_mod_cast h.2.2.1
  have h₄ : (j.2 : ℝ) + 1 ≤ i.2 + (r : ℝ) := by exact_mod_cast h.2.2.2
  rw [mem_unitCell] at hx hy
  rw [mem_closedBall, dist_pi_le_iff', Fin.forall_fin_two]
  simp only [Real.dist_eq, abs_le]
  constructor <;> constructor <;> linarith

private theorem maximal_mono_nonneg {f g : Plane → ℝ} (hf : ∀ x, 0 ≤ f x)
    (h : ∀ x, f x ≤ g x) (x : Plane) : maximalFunction f x ≤ maximalFunction g x := by
  apply iSup₂_le
  intro r hr
  refine le_trans ?_ (le_maximalFunction g x hr)
  gcongr
  rw [Real.eNorm_eq_ofReal (hf y), Real.eNorm_eq_ofReal ((hf y).trans (h y))]
  exact ENNReal.ofReal_le_ofReal (h y)

private theorem maximal_gt_of_integral {f : Plane → ℝ} (hf : Integrable f)
    (hn : ∀ y, 0 ≤ f y) {x : Plane} {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (h : t * 4 * r ^ 2 < ∫ y in closedBall x r, f y) :
    ENNReal.ofReal t < maximalFunction f x := by
  refine lt_of_lt_of_le ?_ (le_maximalFunction f x hr)
  have hpos : 0 < ∫ y in closedBall x r, f y := lt_trans (by positivity) h
  simp_rw [Real.eNorm_eq_ofReal (hn _)]
  rw [volume_closedBall_eq x hr.le, ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn
    (Filter.Eventually.of_forall hn), ← ENNReal.div_eq_inv_mul,
    ← ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_lt_ofReal_iff (by positivity), lt_div_iff₀ (by positivity)]
  linarith

private theorem integral_capture (cells : Finset (ℤ × ℤ)) (g : ℤ × ℤ → Plane → ℝ)
    (hg : ∀ i ∈ cells, Integrable (g i))
    (hn : ∀ i ∈ cells, ∀ x, 0 ≤ g i x)
    (hsupp : ∀ i ∈ cells, ∀ x, x ∉ unitCell i → g i x = 0)
    {s : Finset (ℤ × ℤ)} (hs : s ⊆ cells) {B : Set Plane} (hb : ∀ j ∈ s, unitCell j ⊆ B) :
    (∑ j ∈ s, ∫ y, g j y) ≤ ∫ y in B, ∑ i ∈ cells, g i y := by
  rw [integral_finsetSum _ fun i hi ↦ (hg i hi).integrableOn]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun i hi _ ↦ integral_nonneg (hn i hi)))
  refine Finset.sum_le_sum fun j hj ↦ le_of_eq ?_
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    fun y hy ↦ hsupp j (hs hj) y (fun hc ↦ hy (hb j hj hc))).symm

/-- Combine fine-scale patches in the background with guaranteed full-cell
coverage on the marked set. Cells omitted from both sets can form a boundary
margin, and their masses can still contribute to a marked witness. -/
theorem assembly {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) (L : ℤ) (hL : 0 < L)
    (cells bg marked : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℝ)
    (hc : ∀ i ∈ cells, 0 ≤ i.1 ∧ i.1 < L ∧ 0 ≤ i.2 ∧ i.2 < L)
    (hb : bg ⊆ cells) (hm : marked ⊆ cells) (hd : Disjoint bg marked)
    (ha : ∀ i ∈ cells, 0 ≤ a i) (hab : ∀ i ∈ bg, 1 ≤ a i)
    (hmass : ∑ i ∈ cells, a i ≤ (L : ℝ) ^ 2)
    (hw : ∀ i ∈ marked, ∃ (r : ℤ) (s : Finset (ℤ × ℤ)), 0 < r ∧ s ⊆ cells ∧
      (∀ j ∈ s, i.1 + 1 - r ≤ j.1 ∧ j.1 + 1 ≤ i.1 + r ∧
        i.2 + 1 - r ≤ j.2 ∧ j.2 + 1 ≤ i.2 + r) ∧
      t * 4 * (r : ℝ) ^ 2 < ∑ j ∈ s, a j) :
    (best t - ε) * bg.card + marked.card ≤ best t * (L : ℝ) ^ 2 := by
  classical
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  choose f E hf hn hs hi hmE hE hg hv using fun i : ℤ × ℤ ↦
    exists_patch t ![(i.1 : ℝ), (i.2 : ℝ)] (s := 1) one_pos hε
  let g (i : ℤ × ℤ) (x : Plane) := a i * f i x
  let F (x : Plane) := ∑ i ∈ cells, g i x
  have hgint (i : ℤ × ℤ) (_ : i ∈ cells) : Integrable (g i) := (hf i).const_mul _
  have hgn (i : ℤ × ℤ) (h : i ∈ cells) (x : Plane) : 0 ≤ g i x :=
    mul_nonneg (ha i h) (hn i x)
  have hgs (i : ℤ × ℤ) (_ : i ∈ cells) (x : Plane) (h : x ∉ unitCell i) :
      g i x = 0 := by simp [g, hs i x h]
  have hgi (i : ℤ × ℤ) : (∫ y, g i y) = a i := by
    rw [show g i = fun y ↦ a i * f i y from rfl, integral_const_mul, hi]
    simp
  have hF : Integrable F := integrable_finsetSum _ hgint
  have hFn (x : Plane) : 0 ≤ F x := Finset.sum_nonneg fun i hi ↦ hgn i hi x
  have hFs (x : Plane) (hx : x ∉ square 0 (L : ℝ)) : F x = 0 :=
    Finset.sum_eq_zero fun i hi ↦ hgs i hi x fun y ↦ hx (unitCell_subset (hc i hi) y)
  have hFi : (∫ y, F y) ≤ (L : ℝ) ^ 2 := by
    unfold F
    rw [integral_finsetSum _ hgint]
    simpa only [hgi] using hmass
  -- Use a near-optimal set in each background cell and the entire marked cell elsewhere.
  let D (i : ℤ × ℤ) : Set Plane := if i ∈ bg then E i else unitCell i
  have hD (i : ℤ × ℤ) : D i ⊆ unitCell i := by
    unfold D
    split
    · exact hE i
    · exact Set.Subset.rfl
  have hDm (i : ℤ × ℤ) : MeasurableSet (D i) := by
    unfold D
    split
    · exact hmE i
    · exact measurableSet_square _ _
  let A := ⋃ i ∈ bg ∪ marked, D i
  have hAm : MeasurableSet A :=
    MeasurableSet.biUnion (bg ∪ marked).countable_toSet fun i _ ↦ hDm i
  have hAs : A ⊆ square 0 (L : ℝ) := by
    refine Set.iUnion₂_subset fun i h ↦ (hD i).trans (unitCell_subset (hc i ?_))
    exact Finset.union_subset hb hm h
  have hAg : ∀ x ∈ A, ENNReal.ofReal t < maximalFunction F x := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 hx
    rcases Finset.mem_union.1 hi with h | h
    · have hfx : x ∈ E i := by simpa [D, h] using hx
      refine (hg i x hfx).trans_le (maximal_mono_nonneg (hn i) ?_ x)
      intro y
      calc f i y ≤ g i y := le_mul_of_one_le_left (hn i y) (hab i h)
        _ ≤ F y := Finset.single_le_sum (f := fun j ↦ g j y)
          (fun j hj ↦ hgn j hj y) (hb h)
    · obtain ⟨r, s, hr, hsc, hgeom, hcap⟩ := hw i h
      refine maximal_gt_of_integral hF hFn ht (r := (r : ℝ)) (by exact_mod_cast hr) ?_
      have bound := integral_capture cells g hgint hgn hgs hsc
        (B := closedBall x (r : ℝ)) fun j hj ↦ unitCell_subset_ball (hD i hx) (hgeom j hj)
      simp only [hgi] at bound
      exact hcap.trans_le bound
  refine le_trans ?_ (patch_le t 0 hL' hF hFn hFs hFi hAm hAs hAg)
  have hpair : (↑(bg ∪ marked) : Set (ℤ × ℤ)).PairwiseDisjoint D :=
    fun i _ j _ hij ↦ (unitCell_disjoint hij).mono (hD i) (hD j)
  have hfin (i : ℤ × ℤ) : volume (D i) ≠ ∞ := by
    apply measure_ne_top_of_subset (hD i)
    rw [unitCell, volume_square _ one_pos]
    exact ENNReal.ofReal_ne_top
  unfold A
  rw [measureReal_biUnion_finset hpair (fun i _ ↦ hDm i) (fun i _ ↦ hfin i),
    Finset.sum_union hd]
  apply add_le_add
  · calc (best t - ε) * bg.card = ∑ _ ∈ bg, (best t - ε) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i h ↦ by simpa [D, h] using hv i
  · calc (marked.card : ℝ) = ∑ _ ∈ marked, (1 : ℝ) := by simp
      _ ≤ _ := by
        refine Finset.sum_le_sum fun i h ↦ ?_
        have hn : i ∉ bg := Finset.disjoint_right.1 hd h
        simp [D, hn, unitCell, measureReal_def, volume_square _ one_pos]

/-- If each interior cell either has unit background or has a whole-cell
witness, the failure fraction on the cells without unit background is
controlled by the size of the discarded boundary. -/
theorem assembly_le {t : ℝ} (ht : 0 < t) (L : ℤ) (hL : 0 < L)
    (cells interior : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℝ)
    (hc : ∀ i ∈ cells, 0 ≤ i.1 ∧ i.1 < L ∧ 0 ≤ i.2 ∧ i.2 < L)
    (hi : interior ⊆ cells) (ha : ∀ i ∈ cells, 0 ≤ a i)
    (hmass : ∑ i ∈ cells, a i ≤ (L : ℝ) ^ 2)
    (hw : ∀ i ∈ interior, 1 ≤ a i ∨ ∃ (r : ℤ) (s : Finset (ℤ × ℤ)), 0 < r ∧ s ⊆ cells ∧
      (∀ j ∈ s, i.1 + 1 - r ≤ j.1 ∧ j.1 + 1 ≤ i.1 + r ∧
        i.2 + 1 - r ≤ j.2 ∧ j.2 + 1 ≤ i.2 + r) ∧
      t * 4 * (r : ℝ) ^ 2 < ∑ j ∈ s, a j) :
    (1 - best t) * ((interior.card : ℝ) - (interior.filter (fun i ↦ 1 ≤ a i)).card) ≤
      best t * ((L : ℝ) ^ 2 - interior.card) := by
  let bg := interior.filter fun i ↦ 1 ≤ a i
  have hb : bg ⊆ interior := Finset.filter_subset _ _
  have hcard : ((interior \ bg).card : ℝ) + bg.card = interior.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hb
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε := δ / ((bg.card : ℝ) + 1)
  have hε : 0 < ε := by unfold ε; positivity
  have he : ε * ((bg.card : ℝ) + 1) = δ := div_mul_cancel₀ _ (by positivity)
  have h := assembly ht hε L hL cells bg (interior \ bg) a hc (hb.trans hi)
    (Finset.sdiff_subset.trans hi) Finset.disjoint_sdiff ha
    (fun i hi ↦ (Finset.mem_filter.1 hi).2) hmass fun i hi ↦ by
      obtain ⟨him, hib⟩ := Finset.mem_sdiff.1 hi
      exact (hw i him).resolve_left fun h ↦ hib (Finset.mem_filter.2 ⟨him, h⟩)
  change (1 - best t) * ((interior.card : ℝ) - bg.card) ≤ _
  linarith

end CenteredMaximal.Recursive
