module

public import SquarePacking.Finite.SevenDeletions.Lines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From local alternatives to simultaneous compensation

The 12 marked roots have 96 oriented images. The table gives tests on one
tile, on two disjoint tiles, and on a finite graph. No choices of payers
or compatibility hypotheses about a whole packing are required.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite.SevenDeletions

abbrev Mark := Fin 96
abbrev Group := Fin 36

def Admissible (q : UnitSquare) := q.closedTile ⊆ rect 11 11 ∧ Tilted q

structure Table (A : Lines) where
  eligible : UnitSquare → Mark → Prop
  residual : UnitSquare → Group → Prop
  segment : Mark → Set Parameter
  debt : Mark → ℝ
  rate : Mark → ℝ
  edge : Mark → Mark → Prop
  measurable : ∀ m, MeasurableSet (segment m)
  amount : ∀ m, A.Credit (segment m) (debt m)
  bounds : ∀ m, 0 ≤ debt m ∧ debt m ≤ rate m
  cases : ∀ q, Admissible q →
    A.Credit (A.field.claim q) eleven.target ∨
    (∃ m, eligible q m ∧ A.Credit (A.field.claim q) (eleven.target - debt m)) ∨
    ∃ g, residual q g ∧ A.Credit (A.field.claim q) (eleven.target - (groupCap g : ℝ))
  misses : ∀ q m, eligible q m → Disjoint (segment m) (A.field.claim q)
  neighbor : ∀ q m, eligible q m → ∀ r, Admissible r → Disjoint q.closedTile r.closedTile →
    ¬Disjoint (segment m) (A.field.claim r) →
    A.Credit (A.field.claim r) (eleven.target + rate m)
  exclusive : ∀ q r g, residual q g → residual r g → ¬Disjoint q.closedTile r.closedTile
  different : ∀ q r m n, eligible q m → eligible r n → Disjoint q.closedTile r.closedTile →
    Disjoint (segment m) (segment n) ∧ ∀ p, ¬Disjoint (segment m) (A.field.claim p) →
      ¬Disjoint (segment n) (A.field.claim p) → edge m n
  pair : ∀ m n, edge m n → debt m + debt n ≤ max (rate m) (rate n)
  triangle : ∀ m n l, edge m n → edge m l → ¬edge n l

namespace Table

variable {A : Lines} (D : Table A)

private theorem label (q : UnitSquare) (h : Admissible q) :
    ∃ m g, (eleven.target : ℝ) ≤ A.μ.real (A.field.claim q) ∨
      (D.eligible q m ∧ (eleven.target : ℝ) - D.debt m ≤ A.μ.real (A.field.claim q)) ∨
       D.residual q g ∧ (eleven.target : ℝ) - groupCap g ≤ A.μ.real (A.field.claim q) := by
  rcases D.cases q h with hc | ⟨m,hm,hc⟩ | ⟨g,hg,hc⟩
  · exact ⟨0,0,.inl (A.credit hc)⟩
  · exact ⟨m,0,.inr (.inl ⟨hm,A.credit hc⟩)⟩
  · exact ⟨0,g,.inr (.inr ⟨hg,A.credit hc⟩)⟩

include D in
theorem assemble (tile : Fin 114 → UnitSquare) (ha : ∀ i, Admissible (tile i))
    (hd : Pairwise fun i j => Disjoint (tile i).closedTile (tile j).closedTile) :
    Nonempty (Compensation A.field tile eleven.target) := by
  classical
  choose m g cases using fun i => D.label _ (ha i)
  let claim := fun i => A.field.claim (tile i)
  let S := fun i => D.segment (m i)
  let active := fun i => D.eligible (tile i) (m i)
  let busy := fun i => ∃ j, ¬Disjoint (S i) (claim j)
  let payer := fun i => Function.invFun (fun j : Fin 114 => ¬Disjoint (S i) (claim j)) True
  have pick (i) (h : busy i) : ¬Disjoint (S i) (claim (payer i)) := by
    obtain ⟨j,hj⟩ := h
    exact of_eq_true (Function.invFun_eq (f := fun j => ¬Disjoint (S i) (claim j))
      ⟨j,eq_true hj⟩)
  let requests := fun j => Finset.univ.filter fun i => active i ∧ busy i ∧ payer i = j
  let vacant := fun i => if active i ∧ ¬busy i then S i else ∅
  let recipient := fun k => Function.invFun (fun i => D.residual (tile i) k) True
  let surplus := fun i => max 0 (A.μ.real (claim i) - eleven.target)
  have recv (i k) (h : D.residual (tile i) k) : recipient k = i := by
    have hit : D.residual (tile (recipient k)) k :=
      of_eq_true (Function.invFun_eq (f := fun i => D.residual (tile i) k) ⟨i,eq_true h⟩)
    exact by_contra fun hn => D.exclusive _ _ _ hit h (hd hn)
  have req {i j} (h : i ∈ requests j) : active i ∧ ¬Disjoint (S i) (claim j) := by
    obtain ⟨_,hi,hb,rfl⟩ := Finset.mem_filter.mp h
    exact ⟨hi,pick i hb⟩
  have rate {i j} (h : i ∈ requests j) : D.rate (m i) ≤ surplus j := by
    obtain ⟨hi,hu⟩ := req h
    have hne : i ≠ j := fun he => hu (he ▸ D.misses _ _ hi)
    have pay := A.credit (D.neighbor _ _ hi _ (ha j) (hd hne) hu)
    exact le_max_of_le_right (le_sub_iff_add_le'.mpr pay)
  have adj (j i) (hi : i ∈ requests j) (k) (hk : k ∈ requests j) (hne : i ≠ k) :
      D.edge (m i) (m k) :=
    (D.different _ _ _ _ (req hi).1 (req hk).1 (hd hne)).2 _ (req hi).2 (req hk).2
  have unused (i j) : Disjoint (vacant i) (claim j) := by
    dsimp [vacant]
    split
    · rename_i h
      exact by_contra fun hn => h.2 ⟨j,hn⟩
    · simp
  have meas (i) : MeasurableSet (vacant i) := by
    dsimp [vacant]
    split
    · exact D.measurable _
    · exact MeasurableSet.empty
  refine ⟨⟨vacant, meas, unused, ?_, recipient, surplus, fun _ => le_max_left _ _,
    fun i => D.debt (m i), requests, fun i k => D.edge (m i) (m k), adj,
    fun _ _ _ => D.triangle _ _ _, fun _ _ h => (D.bounds _).2.trans (rate h),
    fun j i hi k hk hne => (D.pair _ _ (adj j i hi k hk hne)).trans
      (max_le (rate hi) (rate hk)), ?_⟩⟩
  · intro i j hne
    dsimp [vacant]
    split_ifs with hi hj
    · exact (D.different _ _ _ _ hi.1 hj.1 (hd hne)).1
    all_goals simp
  intro i
  let payment := fun j => if i ∈ requests j then D.debt (m i) else 0
  let award := fun k => if recipient k = i then (groupCap k : ℝ) else 0
  have hp (j) (_ : j ∈ Finset.univ) : 0 ≤ payment j := by
    dsimp [payment]
    split <;> simp [D.bounds]
  have hg (k) (_ : k ∈ Finset.univ) : 0 ≤ award k := by
    dsimp [award]
    split <;> positivity
  change (eleven.target : ℝ) + max 0 (A.μ.real (claim i) - eleven.target) ≤
    A.μ.real (claim i ∪ vacant i) + (∑ j, payment j) + ∑ k, award k
  rw [measureReal_union (unused i i).symm (meas i), add_max, add_zero, add_sub_cancel]
  have pp := Finset.sum_nonneg hp
  have pg := Finset.sum_nonneg hg
  have pv : 0 ≤ A.μ.real (vacant i) := measureReal_nonneg
  refine max_le ?_ (by linarith)
  rcases cases i with hc | ⟨hi,hc⟩ | ⟨hk,hc⟩ <;> change _ ≤ A.μ.real (claim i) at hc
  · linarith
  · by_cases hb : busy i
    · have he : i ∈ requests (payer i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hb,rfl⟩
      have bound := Finset.single_le_sum hp (Finset.mem_univ (payer i))
      rw [show payment (payer i) = D.debt (m i) from ite_eq_left he] at bound
      linarith
    · have hv : vacant i = S i := ite_eq_left ⟨hi,hb⟩
      have bound : D.debt (m i) ≤ A.μ.real (vacant i) := hv.symm ▸ A.credit (D.amount _)
      linarith
  · have bound := Finset.single_le_sum hg (Finset.mem_univ (g i))
    rw [show award (g i) = (groupCap (g i) : ℝ) from ite_eq_left (recv _ _ hk)] at bound
    linarith

include D in
theorem checks (cost : A.cost ≤ eleven.cost) : NeighborChecks :=
  ⟨A.field, A.total.le.trans cost,
    fun tile hc ht hd => D.assemble tile (fun i => ⟨hc i,ht i⟩) hd⟩

end Table

end SquarePacking.Finite.SevenDeletions
