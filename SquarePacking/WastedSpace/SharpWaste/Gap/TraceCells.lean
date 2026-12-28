module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ResetWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Covering a family of windows by occupied columns -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

namespace TraceGrid

variable {d L : ℝ} {I : Finset ℕ} {T : ℕ → Set ℝ}

/-- The averaging width is 64d. Four disjoint cells fit in that width.
A mask includes the right end of every window starting in its cell. -/
def left (d : ℝ) (j : ℕ) := j * (16 * d)
def cell (d : ℝ) (j : ℕ) := Ico (left d j) (left d j + 16 * d)
def mask (d : ℝ) (j : ℕ) := Icc (left d j) (left d j + 80 * d)

open Classical in
def selected (L d : ℝ) (I : Finset ℕ) (T : ℕ → Set ℝ) : Finset (ℕ × ℕ) :=
  (I ×ˢ Finset.range (⌊L / (16 * d)⌋₊ + 1)).filter
    (fun k => ∃ z ∈ T k.1, z ∈ cell d k.2)

theorem row {k} (mem : k ∈ selected L d I T) : k.1 ∈ I := by
  classical
  exact (Finset.mem_product.mp (Finset.mem_filter.mp mem).1).1

theorem witness {k} (mem : k ∈ selected L d I T) : ∃ z ∈ T k.1, z ∈ cell d k.2 := by
  classical
  exact (Finset.mem_filter.mp mem).2

theorem cover (pd : 0 < d) (board : ∀ i ∈ I, T i ⊆ Icc 0 L)
    (i : ℕ) (hi : i ∈ I) (x : ℝ) (hx : x ∈ T i) :
    ∃ k ∈ selected L d I T, k.1 = i ∧ x ∈ cell d k.2 := by
  classical
  obtain ⟨nx,xl⟩ := board i hi hx
  have pw : 0 < 16 * d := by positivity
  let j := ⌊x / (16 * d)⌋₊
  have hit : x ∈ cell d j := by
    refine ⟨(le_div_iff₀ pw).mp (Nat.floor_le (div_nonneg nx pw.le)),?_⟩
    unfold left j
    linarith [(div_lt_iff₀ pw).mp (Nat.lt_floor_add_one (x / (16 * d)))]
  refine ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,?_⟩,x,hx,hit⟩,rfl,hit⟩
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.floor_mono (div_le_div_of_nonneg_right xl pw.le)))

theorem padded {x t : ℝ} {j : ℕ} (hx : x ∈ cell d j) (ht : t ∈ Icc 0 (64 * d)) :
    x + t ∈ mask d j := by
  obtain ⟨a,b⟩ := hx
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem cell_volume (d : ℝ) (j : ℕ) : volume (cell d j) = ENNReal.ofReal (16 * d) := by
  rw [cell,Real.volume_Ico,add_sub_cancel_left]

theorem unique (pd : 0 < d) {i j : ℕ} {x : ℝ} (hx : x ∈ cell d i)
    (hy : x ∈ cell d j) : i = j := by
  have close (k l : ℕ) (a : x ∈ cell d k) (b : x ∈ cell d l) : l ≤ k := by
    by_contra! lt
    have far : (k : ℝ) + 1 ≤ l := by exact_mod_cast lt
    have h := mul_le_mul_of_nonneg_right far (by positivity : 0 ≤ 16 * d)
    unfold cell left at a b
    linarith [a.2,b.1]
  exact le_antisymm (close _ _ hy hx) (close _ _ hx hy)

/-- A cell meeting an interval difference can exceed it only near
one of the four endpoints. No regularity is needed of the test set T. -/
private theorem cell_error (pd : 0 < d) {U V : Set ℝ}
    (hu : OrdConnected U) (bu : BddBelow U ∧ BddAbove U)
    (hv : OrdConnected V) (bv : BddBelow V ∧ BddAbove V)
    {j : ℕ} {t x : ℝ} (mem : t ∈ U \ V) (ht : t ∈ cell d j) (hx : x ∈ cell d j) :
    x ∈ U \ V ∨ x - 16 * d ∈ edgeZone U (32 * d) ∪ edgeZone V (32 * d) := by
  have dx : x - (x - 16 * d) ∈ Icc 0 (32 * d) := ⟨by linarith,by linarith⟩
  have dt : t - (x - 16 * d) ∈ Icc 0 (32 * d) :=
    ⟨by linarith [ht.1,hx.2],by linarith [ht.2,hx.1]⟩
  by_cases inside : x ∈ U
  · by_cases out : x ∈ V
    · exact .inr (.inr (edge_hit hv bv.1 bv.2 dx dt (by simpa using out)
        (by simpa using mem.2)))
    exact .inl ⟨inside,out⟩
  exact .inr (.inl (edge_hit hu bu.1 bu.2 dt dx (by simpa using mem.1)
    (by simpa using inside)))

theorem width (pd : 0 < d) {U V : ℕ → Set ℝ}
    (sub : ∀ i ∈ I, T i ⊆ U i \ V i)
    (hu : ∀ i ∈ I, OrdConnected (U i)) (bu : ∀ i ∈ I, BddBelow (U i) ∧ BddAbove (U i))
    (hv : ∀ i ∈ I, OrdConnected (V i)) (bv : ∀ i ∈ I, BddBelow (V i) ∧ BddAbove (V i)) :
    (∑ k ∈ selected L d I T, volume (cell d k.2)) ≤
      (∑ i ∈ I, volume (U i \ V i)) + I.card * ENNReal.ofReal (128 * d) := by
  let J := selected L d I T
  have maps : MapsTo Prod.fst (J : Set (ℕ × ℕ)) (I : Set ℕ) := fun _ hk => row hk
  rw [← Finset.sum_fiberwise_of_maps_to maps,← nsmul_eq_mul,← Finset.sum_const,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  let F := J.filter fun k => k.1 = i
  have apart : PairwiseDisjoint (F : Set (ℕ × ℕ)) (fun k => cell d k.2) := by
    intro k hk l hl ne
    apply disjoint_left.mpr
    intro x hx hy
    exact ne (Prod.ext ((Finset.mem_filter.mp hk).2.trans (Finset.mem_filter.mp hl).2.symm)
      (unique pd hx hy))
  rw [← measure_biUnion_finset apart (fun _ _ => measurableSet_Ico)]
  let E := edgeZone (U i) (32 * d) ∪ edgeZone (V i) (32 * d)
  have inside : (⋃ k ∈ F, cell d k.2) ⊆ (U i \ V i) ∪ (· + -(16 * d)) ⁻¹' E := by
    intro x hx
    obtain ⟨k,hk,hit⟩ := mem_iUnion₂.mp hx
    obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hk
    obtain ⟨t,ht,live⟩ := witness mem
    rw [eq] at ht
    exact cell_error pd (hu i hi) (bu i hi) (hv i hi) (bv i hi) (sub i hi ht) live hit
  apply ((measure_mono inside).trans (measure_union_le ..)).trans
  rw [measure_preimage_add_right]
  apply add_le_add le_rfl
  apply ((measure_union_le ..).trans (add_le_add
    (edgeZone_volume _ (by positivity)) (edgeZone_volume _ (by positivity)))).trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end TraceGrid

end SquarePacking.WastedSpace.SharpWaste.Gap
