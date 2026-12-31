module

public import SquarePacking.SquareCovering.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Assembling covers with a common list of angles

Costs are upper bounds on actual integer tile counts. Every operation keeps
the same list, including a quarter turn of an entire piece.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Construction

abbrev Region := ℝ → ℝ → Prop

def box (w h : ℝ) : Region := fun x y => x ∈ Icc 0 w ∧ y ∈ Icc 0 h

def Build (A : Set ℝ) (c : ℝ) (U : Region) : Prop :=
  ∃ (n : ℕ) (t : Fin n → UnitSquare), (n : ℝ) ≤ c ∧ (∀ i, (t i).angle ∈ A) ∧
    ∀ x y, U x y → ∃ i, (x, y) ∈ (t i).closedTile

namespace Build

variable {A : Set ℝ} {U V T : Region} {c d : ℝ}

theorem family {ι : Type*} [Fintype ι] (t : ι → UnitSquare)
    (cost : (Fintype.card ι : ℝ) ≤ c) (ang : ∀ i, (t i).angle ∈ A)
    (hit : ∀ x y, U x y → ∃ i, (x, y) ∈ (t i).closedTile) : Build A c U := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨_, t ∘ e, cost, fun i => ang _, fun x y h => ?_⟩
  obtain ⟨i, hi⟩ := hit x y h
  exact ⟨e.symm i, by simpa using hi⟩

theorem mono (h : Build A c U) (le : c ≤ d) (sub : ∀ x y, V x y → U x y) :
    Build A d V := by
  obtain ⟨n, t, cost, ang, hit⟩ := h
  exact ⟨n, t, cost.trans le, ang, fun x y h => hit x y (sub x y h)⟩

theorem add (h : Build A c U) (k : Build A d V) (sub : ∀ x y, T x y → U x y ∨ V x y) :
    Build A (c + d) T := by
  obtain ⟨n, t, cost, ang, hit⟩ := h
  obtain ⟨m, u, cost', ang', hit'⟩ := k
  apply family (Sum.elim t u)
  · simpa using add_le_add cost cost'
  · exact fun i => Sum.rec ang ang' i
  · intro x y p
    rcases sub x y p with l | r
    · obtain ⟨i, hi⟩ := hit x y l
      exact ⟨Sum.inl i, hi⟩
    · obtain ⟨i, hi⟩ := hit' x y r
      exact ⟨Sum.inr i, hi⟩

theorem union (h : Build A c U) (k : Build A d V) :
    Build A (c + d) (fun x y => U x y ∨ V x y) := h.add k fun _ _ p => p

/-- Join consecutive strips, rows or columns with an affine count. -/
theorem layers (n : ℕ) (a b : ℝ) (R : ℕ → Region)
    (h : ∀ i < n, Build A (a + b * i) (R i)) :
    Build A (n * a + b * n * (n - 1 : ℝ) / 2) (fun x y => ∃ i < n, R i x y) := by
  induction n with
  | zero =>
    refine ⟨0, Fin.elim0, by simp, fun i => i.elim0, ?_⟩
    rintro _ _ ⟨i, hi, -⟩
    omega
  | succ n ih =>
    have u := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    refine (u.union (h n (by omega))).mono (by push_cast; exact le_of_eq (by ring)) ?_
    rintro x y ⟨i, hi, p⟩
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl | lt
    · exact Or.inr p
    · exact Or.inl ⟨i, lt, p⟩

theorem move (h : Build A c U) (a b : ℝ) :
    Build A c (fun x y => U (x - a) (y - b)) := by
  obtain ⟨n, t, cost, ang, hit⟩ := h
  refine ⟨n, fun i => (t i).translate (a, b), cost, ang, fun x y p => ?_⟩
  obtain ⟨i, hi⟩ := hit _ _ p
  exact ⟨i, ((t i).mem_closedTile_translate _ _).mpr hi⟩

theorem turn (h : Build A c U) (a b : ℝ) :
    Build A c (fun x y => U (y - b) (a - x)) := by
  obtain ⟨n, t, cost, ang, hit⟩ := h
  let f (i : Fin n) : UnitSquare := ⟨(a - (t i).center.2, b + (t i).center.1), (t i).angle⟩
  refine ⟨n, f, cost, ang, fun x y p => ?_⟩
  obtain ⟨i, hi⟩ := hit _ _ p
  have e : (f i).coord (x, y) =
      (-((t i).coord (y - b, a - x)).2, ((t i).coord (y - b, a - x)).1) := by
    ext <;> simp only [f, UnitSquare.coord] <;> ring
  refine ⟨i, ?_⟩
  simp only [UnitSquare.closedTile, mem_preimage, mem_prod, mem_Icc, e] at hi ⊢
  exact ⟨⟨by linarith [hi.2.2], by linarith [hi.2.1]⟩, hi.1⟩

theorem halfTurn (h : Build A c U) (a b : ℝ) :
    Build A c (fun x y => U (a - x) (b - y)) := by
  simpa using (h.turn 0 0).turn a b

theorem upright (ha : 0 ∈ A) {w h : ℕ} (hw : 0 < w) (hh : 0 < h) :
    Build A (w * (h : ℝ)) (box w h) := by
  apply family (grid w h)
  · simp
  · exact fun _ => ha
  · exact fun x y p => grid_covers hw hh (x, y) p

/-- A column starts at any real height. Its last tile covers the top edge. -/
theorem column (ha : 0 ∈ A) (a b : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    Build A (h + 1) (fun x y => a ≤ x ∧ x ≤ a + 1 ∧ b ≤ y ∧ y ≤ b + h) := by
  have c := (upright ha (w := 1) (h := ⌊h⌋₊ + 1) (by decide) (by omega)).move a b
  refine c.mono (by push_cast; linarith [Nat.floor_le hh]) ?_
  rintro x y ⟨hx, hx', hy, hy'⟩
  simp only [box, mem_Icc, Nat.cast_one, Nat.cast_add]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith [Nat.lt_floor_add_one h]⟩

theorem count {L : ℝ} {s : Finset ℝ} (h : Build (s : Set ℝ) c (box L L))
    (hs : s.card ≤ 3) : (number 3 L : ℝ) ≤ c := by
  obtain ⟨n, t, cost, ang, hit⟩ := h
  classical
  have hc : CanCover 3 n L := by
    refine ⟨t, fun p hp => hit _ _ hp, usesAtMost_of_mem (S := s.image orientation) ?_ ?_⟩
    · exact_mod_cast Finset.card_image_le.trans hs
    · exact fun i => Finset.mem_image_of_mem _ (ang i)
  exact (Nat.cast_le.mpr hc.number_le).trans cost

end Build
end SquarePacking.SquareCovering.Construction
