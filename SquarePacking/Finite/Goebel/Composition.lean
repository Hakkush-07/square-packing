module

public import SquarePacking.Deficiency.Basic
public import SquarePacking.WastedSpace.Staircase.Regions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Four rectangles and upright extensions

The two non-grid inputs are the two shapes from the
rational certificates, expressed in their own local coordinate systems.
The geometry of the join leaves a rectangular hole of width 3 - f and
height f. No agreement of the angles on opposite sides of a cut is needed.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel.Composition

open Set WastedSpace.Staircase

def offset : ℝ := 651401 / 1000000

/-- Supply the two local packings in the orientations used in the final board. -/
def Blocks : Prop :=
  Fits univ (box (21 + offset) (11 + offset)) 237 ∧
  Fits univ (box (12 + offset) (25 + offset)) 307

/-- Place the two certified blocks against opposite corners of the 24 by 25
grid. The opposite 15 by 11 grid fits above the second block. -/
theorem join (blocks : Blocks) :
    Fits univ (box (36 + offset) (36 + offset)) 1309 := by
  let f := offset
  have hf : 0 < f := by norm_num [f, offset]
  have hf' : f < 1 := by norm_num [f, offset]
  let board := box (36 + f) (36 + f)
  let U := {z : Point | z ∈ board ∧ z.1 < 21 + f ∧ 25 < z.2}
  let V := {z : Point | z ∈ board ∧ 24 < z.1 ∧ z.2 < 25 + f}
  let R := {z : Point | z ∈ board ∧ 21 + f < z.1 ∧ 25 + f < z.2}
  have a : Fits univ U 237 := by
    apply blocks.1.move 0 25
    rintro z ⟨h, h', g, g'⟩
    change z.1 < 21 + f at h'
    change z.2 < 11 + f at g'
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> dsimp <;> linarith
  have b : Fits univ V 307 := by
    apply blocks.2.move 24 0
    rintro z ⟨h, h', g, g'⟩
    change z.1 < 12 + f at h'
    change z.2 < 25 + f at g'
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> dsimp <;> linarith
  have c : Fits univ (box 24 25) 600 := by
    have grid := Fits.grid (mem_univ 0) 24 25
    norm_num at grid
    exact grid
  have d : Fits univ R 165 := by
    have grid := Fits.grid (mem_univ 0) 15 11
    norm_num at grid
    apply grid.move (21 + f) (25 + f)
    rintro z ⟨h, h', g, g'⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> dsimp <;> linarith
  have ab := a.add b (subset_union_left (t := V)) subset_union_right (by
    rintro z ⟨_, h, _⟩ ⟨_, g, _⟩
    linarith)
  have cd := c.add d (subset_union_left (t := R)) subset_union_right (by
    rintro z ⟨_, _, _, h⟩ ⟨_, _, g⟩
    linarith)
  have fits : Fits univ board (237 + 307 + (600 + 165)) := by
    apply ab.add cd
    · rintro z (hz | hz) <;> exact hz.1
    · rintro z (⟨h, h', g, g'⟩ | hz)
      · exact ⟨h, by linarith, g, by linarith⟩
      · exact hz.1
    · rintro z (⟨_, hu, hu'⟩ | ⟨_, hu, hu'⟩) (⟨_, hv, _, hv'⟩ | ⟨_, hv, hv'⟩) <;> linarith
  exact fits.lower (by norm_num)

/-- One upright layer preserves the excess and the original orientation budget. -/
theorem layer {A : Set ℝ} (ha : 0 ∈ A) (m : ℕ) {f d : ℝ} (hf : 0 ≤ f)
    (base : Fits A (box (m + f) (m + f)) ((m : ℝ) ^ 2 + d)) :
    Fits A (box (m + 1 + f) (m + 1 + f)) (((m : ℝ) + 1) ^ 2 + d) := by
  let L : ℝ := m + f
  let U := {z : Point | z ∈ box (L + 1) (L + 1) ∧ L < z.2}
  let V := {z : Point | z ∈ box (L + 1) (L + 1) ∧ L < z.1 ∧ z.2 < L}
  have top : Fits A U (m + 1) := by
    have grid : Fits A (box (m + 1) 1) (m + 1) := by simpa using Fits.grid ha (m+1) 1
    apply grid.move 0 L
    rintro z ⟨h, h', g, g'⟩
    dsimp [U, L, box]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> linarith
  have right : Fits A V m := by
    have grid : Fits A (box 1 m) m := by simpa using Fits.grid ha 1 m
    apply grid.move L 0
    rintro z ⟨h, h', g, g'⟩
    dsimp [V, L, box]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have border := top.add right (subset_union_left (t := V)) subset_union_right (by
    rintro z ⟨_, h⟩ ⟨_, _, h'⟩
    exact h.not_ge h'.le)
  rw [show (m : ℝ) + 1 + f = L + 1 by dsimp [L]; ring]
  apply Fits.lower (b := (m : ℝ) ^ 2 + d + (m + 1 + m)) _ (by linarith)
  apply base.add border
  · rintro z ⟨x, x', y, y'⟩
    exact ⟨x, x'.trans (lt_add_one _), y, y'.trans (lt_add_one _)⟩
  · rintro z (hz | hz) <;> exact hz.1
  · rintro z ⟨_, x, _, y⟩ (⟨_, h⟩ | ⟨_, h, _⟩)
    · exact h.not_ge y.le
    · exact h.not_ge x.le

/-- Repeated upright layers preserve both the allowed angles and the excess over the grid. -/
theorem extend {A : Set ℝ} (ha : 0 ∈ A) {k m : ℕ} (km : k ≤ m)
    {f d : ℝ} (hf : 0 ≤ f)
    (base : Fits A (box (k + f) (k + f)) ((k : ℝ) ^ 2 + d)) :
    Fits A (box (m + f) (m + f)) ((m : ℝ) ^ 2 + d) := by
  induction m, km using Nat.le_induction with
  | base => exact base
  | succ i _ ih => simpa only [Nat.cast_succ] using layer ha i hf ih

/-- Given the two external inputs the side bound holds after any number of layers. -/
theorem upper (blocks : Blocks) {m : ℕ} (hm : 36 ≤ m) :
    minimumSide (m ^ 2 + 13) ≤ m + offset := by
  have hf : 0 ≤ offset := by norm_num [offset]
  have h : Fits univ (box (m + offset) (m + offset)) ((m : ℝ) ^ 2 + 13) := by
    apply extend (mem_univ 0) hm hf
    norm_num
    exact join blocks
  obtain ⟨n, P, hn, _⟩ := h.toPacking
  have hp : 0 ≤ (m : ℝ) + offset := by positivity
  apply minimumSide_le_iff.mpr
  refine ⟨hp, (nonempty_packing_iff hp hp).mpr (le_trans (b := n) ?_ ?_)⟩
  · exact_mod_cast hn
  · simpa using P.card_le_packingNumber hp hp

theorem improve1309 (blocks : Blocks) :
    minimumSide 1309 ≤ 36 + offset ∧ 36 + offset < 19 + 25 / Real.sqrt 2 := by
  constructor
  · simpa using upper blocks (m := 36) le_rfl
  · rw [← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity : 0 < Real.sqrt 2)]
    unfold offset
    have : Real.sqrt 2 < 1415 / 1000 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith

end SquarePacking.Goebel.Composition
