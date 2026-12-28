module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TracePanels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform overlap and area of the end rectangles -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

namespace TraceGrid

variable {J : Finset (ℕ × ℕ)} {Y : ℕ × ℕ → ℝ} {d s γ W : ℝ}

/-- Two rectangles in the same column cannot meet if the observed
heights are separated. The horizontal enlargement meets at most
seven columns. The argument applies also to the outer phase patches. -/
theorem overlap (pd : 0 < d) (hs : |s| ≤ d) (small : 196 * |γ| ≤ 1)
    (sep : ∀ k ∈ J, ∀ l ∈ J, k.2 = l.2 → k.1 ≠ l.1 → 14 * d < |Y k - Y l|)
    {Q : ℕ × ℕ → Set Point} (sub : ∀ k ∈ J, Q k ⊆ tube d s γ k.2 (Y k)) (z : Point) :
    (∑ k ∈ J, (Q k).indicator (fun _ => (1 : ℝ)) z) ≤ 7 := by
  classical
  let S := J.filter fun k => z ∈ Q k
  have hit (k) (hk : k ∈ S) :=
    tube_extent hs small (sub k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2)
  have inj : InjOn Prod.snd (S : Set (ℕ × ℕ)) := by
    intro k hk l hl eq
    refine Prod.ext ?_ eq
    by_contra ne
    have far := sep k (Finset.mem_filter.mp hk).1 l (Finset.mem_filter.mp hl).1 eq ne
    have a := abs_le.mp (hit k hk).2
    have b := abs_le.mp (hit l hl).2
    exact far.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)
  have size : S.card ≤ 7 := by
    rcases S.eq_empty_or_nonempty with empty|ne
    · simp [empty]
    obtain ⟨k,hk,first⟩ := Finset.exists_min_image S Prod.snd ne
    have limit : S.image Prod.snd ⊆ Finset.Ico k.2 (k.2 + 7) := by
      intro j hj
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hj
      refine Finset.mem_Ico.mpr ⟨first l hl,?_⟩
      by_contra! far
      have delta : (k.2 : ℝ) + 7 ≤ l.2 := by exact_mod_cast far
      have a := abs_le.mp (hit k hk).1
      have b := abs_le.mp (hit l hl).1
      unfold center left at a b
      linarith only [a.2,b.1,pd,mul_le_mul_of_nonneg_right delta pd.le]
    simpa only [Finset.card_image_of_injOn inj,Nat.card_Ico,Nat.add_sub_cancel_left]
      using Finset.card_le_card limit
  have eq : (∑ k ∈ J, (Q k).indicator (fun _ => (1 : ℝ)) z) = (S.card : ℝ) := by
    unfold S
    rw [← Finset.sum_boole]
    simp [Set.indicator]
  rw [eq]
  exact_mod_cast size

theorem width_real (nw : 0 ≤ W)
    (width : (∑ k ∈ J, volume (cell d k.2)) ≤ ENNReal.ofReal W) :
    (J.card : ℝ) * (16 * d) ≤ W := by
  simp only [cell_volume,Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast] at width
  rwa [← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_le_ofReal_iff nw] at width

/-- At each end only the part within one rise of the central height
can project beyond the observed leaf. -/
def collar (d γ : ℝ) (j : ℕ) (y : ℝ) :=
  panel (center d j,y) (49 * d) (rise d γ)

theorem area (pd : 0 < d) (small : 196 * |γ| ≤ 1)
    (width : (J.card : ℝ) * (16 * d) ≤ W) {Q : ℕ × ℕ → Set Point}
    (sub : ∀ k ∈ J, Q k ⊆ tube d s γ k.2 (Y k)) :
    (∑ k ∈ J, volume.real (Q k)) ≤ 49 * d * W := by
  have nr := rise_bounds pd.le small
  have bound (k) (hk : k ∈ J) : volume.real (Q k) ≤ 49 * d * (16 * d) := by
    apply (measureReal_mono (sub k hk) (by
      rw [tube_eq]; exact (isCompact_Icc.prod isCompact_Icc).measure_ne_top)).trans
    rw [tube_eq,panel,rectangle_area (by dsimp; linarith) (by dsimp; linarith [nr.1])]
    dsimp
    linarith only [mul_le_mul_of_nonneg_left nr.2 pd.le]
  apply (Finset.sum_le_sum bound).trans
  rw [Finset.sum_const,nsmul_eq_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left width (by positivity)

theorem collar_area (pd : 0 < d) (width : (J.card : ℝ) * (16 * d) ≤ W)
    (γ : ℝ) (Y : ℕ × ℕ → ℝ) :
    (∑ k ∈ J, volume.real (collar d γ k.2 (Y k))) ≤ 13 * rise d γ * W := by
  have nr : 0 ≤ rise d γ := by unfold rise; positivity
  have bound (k) (_ : k ∈ J) :
      volume.real (collar d γ k.2 (Y k)) ≤ 13 * rise d γ * (16 * d) := by
    rw [collar,panel,rectangle_area (by dsimp; linarith) (by dsimp; linarith)]
    dsimp
    linarith only [mul_nonneg pd.le nr]
  apply (Finset.sum_le_sum bound).trans
  rw [Finset.sum_const,nsmul_eq_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left width (by positivity)

end TraceGrid

end SquarePacking.WastedSpace.SharpWaste.Gap
