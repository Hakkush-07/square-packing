module

public import SquarePacking.Finite.SixDeletions.GridMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reflections and transposition of the corrected array

Reflection reverses the parameter on an interval, but leaves the grid-line
parameter unchanged. Their two phase identities are therefore different.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite.SixDeletions

namespace Layout

def view (a b : ℝ) (i j : Bool) := Prod.map (depth a i) (depth b j)

def turn (q : UnitSquare) (a b : ℝ) (i j : Bool) : UnitSquare :=
  ⟨view a b i j q.center, if i = j then q.angle else -q.angle⟩

def transpose (q : UnitSquare) : UnitSquare := ⟨q.center.swap, -q.angle⟩

theorem depth_twice (a : ℝ) (i : Bool) (x : ℝ) : depth a i (depth a i x) = x := by
  cases i <;> simp [depth]

theorem depth_range {a x : ℝ} (i : Bool) (h : x ∈ Icc 0 a) : depth a i x ∈ Icc 0 a := by
  cases i <;> simp only [depth, Bool.false_eq_true, ↓reduceIte, mem_Icc] <;>
    constructor <;> linarith [h.1, h.2]

theorem turn_tile (q : UnitSquare) (a b : ℝ) (i j : Bool) :
    (turn q a b i j).closedTile = view a b i j ⁻¹' q.closedTile := by
  ext p
  have c : (turn q a b i j).coord p =
      (depth 0 i (q.coord (view a b i j p)).1, depth 0 j (q.coord (view a b i j p)).2) := by
    cases i <;> cases j <;> ext <;> simp [UnitSquare.coord, turn, view, depth] <;> ring
  have keep (k : Bool) (x : ℝ) :
      depth 0 k x ∈ Icc (-(1 / 2)) (1 / 2) ↔ x ∈ Icc (-(1 / 2)) (1 / 2) := by
    cases k
    · exact Iff.rfl
    · simp only [depth, ↓reduceIte, mem_Icc]
      constructor <;> rintro ⟨u, v⟩ <;> constructor <;> linarith
  simp only [UnitSquare.closedTile, mem_preimage, mem_prod, c, keep]

theorem transpose_tile (q : UnitSquare) : (transpose q).closedTile = flip q.closedTile := by
  ext p
  have c : (transpose q).coord p = (q.coord p.swap).swap := by
    ext <;> simp [transpose, UnitSquare.coord] <;> ring
  simp only [flip, UnitSquare.closedTile, mem_preimage, mem_prod, c, Prod.fst_swap, Prod.snd_swap]
  exact and_comm

private theorem depth_preserving (a : ℝ) (i : Bool) :
    MeasurePreserving (depth a i) volume volume := by
  cases i
  · exact MeasurePreserving.id volume
  · exact volume.measurePreserving_sub_left a

private theorem patch_view (a b : ℝ) (i j : Bool) :
    view a b i j ⁻¹' patch a b = patch a b := by
  have e (w z : ℝ) (k : Bool) : depth w k z ∈ Icc 5.8 (w - 5.8) ↔ z ∈ Icc 5.8 (w - 5.8) := by
    cases k
    · exact Iff.rfl
    · simp only [depth, ↓reduceIte, mem_Icc]
      constructor <;> rintro ⟨u, v⟩ <;> constructor <;> linarith
  ext p
  simp only [view, patch, mem_preimage, mem_prod, Prod.map_fst, Prod.map_snd, e]

theorem patch_measurable (a b : ℝ) : MeasurableSet (patch a b) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem patch_real {S : Set Point} (hs : MeasurableSet S) (a b : ℝ) (i j : Bool) :
    volume.real ((view a b i j ⁻¹' S) ∩ patch a b) = volume.real (S ∩ patch a b) := by
  have mp : MeasurePreserving (view a b i j) volume volume :=
    (depth_preserving a i).prod (depth_preserving b j)
  conv_lhs => rw [← patch_view a b i j, ← preimage_inter]
  rw [measureReal_def,
    mp.measure_preimage (hs.inter (patch_measurable _ _)).nullMeasurableSet]
  rfl

def reverseIndex (n : ℕ) (i : Bool) (x : ℕ) := if i then n - 1 - x else x

private theorem reverse_edge {n x : ℕ} (h : x < n) (i : Bool) :
    edge n (reverseIndex n i x) = edge n x := by
  cases i
  · rfl
  · simp only [edge, reverseIndex, ↓reduceIte]
    omega

private theorem reverse_sum (n : ℕ) (i : Bool) (f : ℕ → ℝ) :
    ∑ x ∈ Finset.range n, f (reverseIndex n i x) = ∑ x ∈ Finset.range n, f x := by
  cases i
  · rfl
  · exact Finset.sum_range_reflect f n

variable {a b p j : ℕ}

private theorem board_view {D : Data} (h : D.Checked) (u v : Bool)
    (hp : p < 10 * b + 1) (hj : j < 10 * a) :
    D.board a b (reverseIndex (10 * b + 1) v p) (reverseIndex (10 * a) u j) =
      D.board a b p j := by
  have eh (y : ℕ) : D.H y (reverseIndex (10 * a) u j) = D.H y j := by
    unfold Data.H
    split
    · next hy =>
        cases u
        · rfl
        rw [show reverseIndex (10 * a) true j % 10 = 9 - j % 10 by
          simp only [reverseIndex, ↓reduceIte]; omega]
        exact h.interval y hy _ (Nat.mod_lt _ (by decide))
    · rfl
  have ev (x : ℕ) : D.V x (reverseIndex (10 * b + 1) v p) = D.V x p := by
    unfold Data.V
    split
    · next hx =>
        cases v
        · rfl
        rw [show reverseIndex (10 * b + 1) true p % 10 = (10 - p % 10) % 10 by
          simp only [reverseIndex, ↓reduceIte]; omega]
        exact h.line x hx _ (Nat.mod_lt _ (by decide))
    · rfl
  simp only [Data.board, reverse_edge hp, reverse_edge hj, eh, ev]

theorem fraction_view {S : Set Point} (hs : MeasurableSet S) (u v : Bool)
    (hp : p < 10 * b + 1) (hj : j < 10 * a) :
    fraction (view a b u v ⁻¹' S) p j =
      fraction S (reverseIndex (10 * b + 1) v p) (reverseIndex (10 * a) u j) := by
  let P := reverseIndex (10 * b + 1) v p
  let J := reverseIndex (10 * a) u j
  have hP : depth b v ((p : ℝ) / 10) = (P : ℝ) / 10 := by
    cases v <;> simp only [P, depth, reverseIndex, Bool.false_eq_true, ↓reduceIte]
    push_cast [Nat.cast_sub (show p ≤ 10 * b by omega)]
    ring
  have hJ (t : ℝ) : depth a u ((j + t) / 10) = (J + depth 1 u t) / 10 := by
    cases u <;> simp only [J, depth, reverseIndex, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  have e : part (view a b u v ⁻¹' S) p j = depth 1 u ⁻¹' part S P J := by
    ext t
    have e₁ : t ∈ Icc (0 : ℝ) 1 ↔ depth 1 u t ∈ Icc 0 1 :=
      ⟨depth_range u, fun h => by simpa only [depth_twice] using depth_range u h⟩
    simp only [part, mem_inter_iff, mem_preimage, point, view, Prod.map_apply, hJ, hP, e₁]
  have hm : MeasurableSet (part S P J) :=
    measurableSet_Icc.inter (hs.preimage (by unfold point; fun_prop))
  rw [fraction, e, measureReal_def, (depth_preserving 1 u).measure_preimage hm.nullMeasurableSet]
  rfl

private theorem value_view {D : Data} (h : D.Checked) {S : Set Point} (hs : MeasurableSet S)
    (a b : ℕ) (u v : Bool) :
    D.value a b (view a b u v ⁻¹' S) = D.value a b S := by
  unfold Data.value score
  conv_rhs => rw [← reverse_sum _ v]
  refine Finset.sum_congr rfl fun p hp => ?_
  conv_rhs => rw [← reverse_sum _ u]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [board_view h u v (Finset.mem_range.mp hp) (Finset.mem_range.mp hj),
    fraction_view hs u v (Finset.mem_range.mp hp) (Finset.mem_range.mp hj)]

theorem price_turn {D : Data} (h : D.Checked) (q : UnitSquare) (a b : ℕ) (u v : Bool) :
    D.price a b (turn q a b u v).closedTile = D.price a b q.closedTile := by
  have hs := q.isClosed_closedTile.measurableSet
  have ht : MeasurableSet (flip q.closedTile) := measurable_swap hs
  have e : flip (view a b u v ⁻¹' q.closedTile) = view b a v u ⁻¹' flip q.closedTile := rfl
  rw [Data.price, turn_tile, e, value_view h hs, value_view h ht, patch_real hs]
  rfl

theorem patch_transpose (q : UnitSquare) (a b : ℝ) :
    volume.real (flip q.closedTile ∩ patch b a) =
      volume.real (q.closedTile ∩ patch a b) := by
  have mp : MeasurePreserving (Prod.swap : Point → Point) volume volume :=
    Measure.measurePreserving_swap
  have e : flip q.closedTile ∩ patch b a = flip (q.closedTile ∩ patch a b) := by
    ext p
    simp only [flip, mem_inter_iff, mem_preimage, patch, mem_prod, Prod.fst_swap, Prod.snd_swap]
    rw [and_comm (a := p.2 ∈ _)]
  rw [e, flip, measureReal_def, mp.measure_preimage
    (q.isClosed_closedTile.measurableSet.inter (patch_measurable _ _)).nullMeasurableSet]
  rfl

theorem price_transpose (D : Data) (q : UnitSquare) (a b : ℕ) :
    D.price b a (transpose q).closedTile = D.price a b q.closedTile := by
  rw [Data.price, transpose_tile, flip_flip, patch_transpose, add_comm (D.value b a _)]
  rfl

end Layout

end SquarePacking.Finite.SixDeletions
