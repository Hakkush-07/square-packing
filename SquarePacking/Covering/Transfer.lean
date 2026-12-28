module

public import SquarePacking.Covering.Duality
public import SquarePacking.Deficiency.Basic

/-! # From ordinary packings to the fractional problem

An ordinary packing may have shared boundary points. Strict slack in the
side length lets us move the centers apart while keeping the tiles unit size.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.Covering

private def spread (a : ℝ) (q : UnitSquare) : UnitSquare :=
  ⟨(q.center.1 / a, q.center.2 / a), q.angle⟩

private theorem pullback {a : ℝ} (ha : 0 < a) (lt : a < 1)
    {q : UnitSquare} {p : Point} (hp : p ∈ (spread a q).closedTile) :
    (a * p.1, a * p.2) ∈ q.openTile := by
  have scaled : q.coord (a * p.1, a * p.2) =
      (a * ((spread a q).coord p).1, a * ((spread a q).coord p).2) := by
    ext <;> simp only [UnitSquare.coord, spread] <;> field_simp
  have shrink {x : ℝ} (hx : x ∈ Icc (-(1 / 2)) (1 / 2)) :
      a * x ∈ Ioo (-(1 / 2)) (1 / 2) := by
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  rw [UnitSquare.openTile, mem_preimage, scaled, mem_prod]
  exact ⟨shrink hp.1, shrink hp.2⟩

private theorem unit_weights {ι : Type} [Fintype ι] (q : ι → UnitSquare)
    (h : Pairwise fun i j => Disjoint (q i).closedTile (q j).closedTile) :
    Fractional q (fun _ => 1) := by
  classical
  refine ⟨fun _ => zero_le_one, ?_⟩
  intro p
  by_cases existsTile : ∃ i, p ∈ (q i).closedTile
  · obtain ⟨i, hi⟩ := existsTile
    rw [Finset.sum_eq_single i]
    · rw [indicator_of_mem hi]
    · intro j _ ne
      exact indicator_of_notMem (fun hj => disjoint_left.mp (h ne) hj hi) _
    · simp
  · push Not at existsTile
    simp [indicator_of_notMem, existsTile]

/-- A cover bounds the size of ordinary packings at every strictly smaller
positive side, even when contacts occur and the cover charges points. -/
theorem card_le_budget {ι : Type} [Fintype ι] {x L : ℝ} (hx : 0 < x) (lt : x < L)
    {Θ : Set Real.Angle} (P : Packing ι x x)
    (allowed : ∀ i, orientation (P.tile i).angle ∈ Θ) :
    (Fintype.card ι : ℝ) ≤ budget L Θ := by
  have hL := hx.trans lt
  let a := x / L
  have ha : 0 < a := div_pos hx hL
  have small : a < 1 := (div_lt_one hL).mpr lt
  have lift {z : ℝ} (hz : a * z ∈ Ioo 0 x) : z ∈ Ioo 0 L := by
    have e : a * L = x := div_mul_cancel₀ x hL.ne'
    exact ⟨pos_of_mul_pos_right hz.1 ha.le, lt_of_mul_lt_mul_left (hz.2.trans_eq e.symm) ha.le⟩
  let q (i : ι) := spread a (P.tile i)
  have fit (i : ι) : q i ∈ tests L Θ := by
    refine ⟨?_, allowed i⟩
    intro p hp
    have hi := P.openTile_subset i (pullback ha small hp)
    exact ⟨lift hi.1, lift hi.2⟩
  have separate : Pairwise fun i j => Disjoint (q i).closedTile (q j).closedTile := by
    intro i j ne
    exact disjoint_left.mpr fun _ hi hj => disjoint_left.mp (P.disjoint ne)
      (pullback ha small hi) (pullback ha small hj)
  rw [← duality hL.le Θ]
  exact le_csSup (weights_bddAbove hL.le Θ) ⟨ι, inferInstance, q, fun _ => 1,
    fit, unit_weights q separate, by simp⟩

/-- For unrestricted angles the best saving is a lower bound for the
first successful deletion count. -/
theorem saving_le_deficiency {k : ℕ} (hk : 0 < k) :
    saving k univ ≤ packingDeficiency k := by
  rw [saving, packingDeficiency_real]
  apply sub_le_sub_left
  obtain ⟨x, lo, hi⟩ := exists_between (minimumSide_strictPackingNumber hk)
  obtain ⟨_, ⟨P⟩⟩ := minimumSide_le_iff.mp lo.le
  have hx := (minimumSide_attained (strictPackingNumber k)).1.trans_lt lo
  simpa only [Fintype.card_fin] using card_le_budget hx hi P (Θ := univ) (fun _ => mem_univ _)

end SquarePacking.Covering
