module

public import SquarePacking.Finite.SevenDeletions.Charge

/-! # Compensation for the side-eleven field

A shortfall is paid from a vacant segment, from the surplus of one
other tile, or from a group of mutually exclusive center cells.
The geometric input specifies the requests. The triangle and pair
tests keep a paying tile's total bill below its surplus.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite.SevenDeletions

/-- Four pairs of transposed cells and eight images of each other group. -/
def groupCap (g : Fin 36) : ℕ :=
  if g.val < 8 then 229420 else if g.val < 16 then 41102 else
  if g.val < 20 then 13604 else if g.val < 28 then 2406 else 46202

theorem groupCap_sum : ∑ g, groupCap g = 2607456 := by decide +kernel

/-- Each group can pay a single tile. An unused group may be assigned arbitrarily.
Only the ordinary unclaimed parameters may be placed in the vacant sets. -/
structure Compensation (F : Field) (tile : Fin 114 → UnitSquare) (T : ℝ) where
  vacant : Fin 114 → Set Parameter
  measurable : ∀ i, MeasurableSet (vacant i)
  unused : ∀ i j, Disjoint (vacant i) (F.claim (tile j))
  separate : Pairwise fun i j => Disjoint (vacant i) (vacant j)
  recipient : Fin 36 → Fin 114
  surplus : Fin 114 → ℝ
  nonneg : ∀ j, 0 ≤ surplus j
  bill : Fin 114 → ℝ
  requests : Fin 114 → Finset (Fin 114)
  compatible : Fin 114 → Fin 114 → Prop
  edge : ∀ j, ∀ i ∈ requests j, ∀ k ∈ requests j, i ≠ k → compatible i k
  triangleFree : ∀ i k l, compatible i k → compatible i l → ¬compatible k l
  single : ∀ j, ∀ i ∈ requests j, bill i ≤ surplus j
  pair : ∀ j, ∀ i ∈ requests j, ∀ k ∈ requests j, i ≠ k → bill i + bill k ≤ surplus j
  covers : ∀ i, T + surplus i ≤
    F.μ.real (F.claim (tile i) ∪ vacant i) +
    (∑ j, if i ∈ requests j then bill i else 0) +
    ∑ g, if recipient g = i then (groupCap g : ℝ) else 0

namespace Compensation

variable {F : Field} {tile : Fin 114 → UnitSquare} {T : ℝ} (C : Compensation F tile T)

theorem payment_le (j : Fin 114) : ∑ i ∈ C.requests j, C.bill i ≤ C.surplus j := by
  have hc : (C.requests j).card ≤ 2 := by
    by_contra! h
    obtain ⟨i, hi, k, hk, l, hl, hik, hil, hkl⟩ := Finset.two_lt_card.mp h
    exact C.triangleFree i k l (C.edge j i hi k hk hik)
      (C.edge j i hi l hl hil) (C.edge j k hk l hl hkl)
  interval_cases he : (C.requests j).card
  · rw [Finset.card_eq_zero.mp he, Finset.sum_empty]
    exact C.nonneg j
  · obtain ⟨i, h⟩ := Finset.card_eq_one.mp he
    simpa [h] using C.single j i (by simp [h])
  · obtain ⟨i, k, hik, h⟩ := Finset.card_eq_two.mp he
    simpa [h, hik] using C.pair j i (by simp [h]) k (by simp [h]) hik

include C in
theorem bound (hd : Pairwise fun i j => Disjoint (tile i).closedTile (tile j).closedTile) :
    114 * T ≤ F.μ.real univ + 2607456 := by
  have mass : ∑ i, F.μ.real (F.claim (tile i) ∪ C.vacant i) ≤ F.μ.real univ := by
    apply sum_mass_le F.finite (fun i => (F.measurable (tile i)).union (C.measurable i))
    intro i j hij
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨F.disjoint (hd hij), (C.unused j i).symm⟩,
       disjoint_union_right.mpr ⟨C.unused i j, C.separate hij⟩⟩
  have payments : (∑ i, ∑ j, if i ∈ C.requests j then C.bill i else 0) ≤ ∑ j, C.surplus j := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    simpa only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] using
      C.payment_le j
  have groups : (∑ i, ∑ g, if C.recipient g = i then (groupCap g : ℝ) else 0) = 2607456 := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact_mod_cast groupCap_sum
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => C.covers i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at h
  linarith

end Compensation
end SquarePacking.Finite.SevenDeletions
