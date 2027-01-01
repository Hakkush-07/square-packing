module

public import SquarePacking.Deficiency.Rectangle.Relative
public import SquarePacking.Deficiency.Rectangle.Extension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical blocks below the top of a wide rectangle

Use the padded board only to obtain a strip. The upper exclusion leaves
every column tile on the original board, including all translated rows.
The allowance floor shares one budget e over the n + 1 interfaces. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.Rectangle

open WastedSpace.SharpWaste StripFlow ColumnPitch StripCover

open Columns

def pitchBudget (s T Z : ℝ) := 5 * Z + 33 * s * T

def faceBudget (s e T Z : ℝ) := e + 2 * pitchBudget s T Z

def relativeBudget (H e T Z : ℝ) := 16 * (4 * (e + 2 * Z) + (4 * Z + 2 * (T / H)))

def trimBudget (H s e Z : ℝ) := 112 * (s / H) * (12 * e + 84 * Z)

variable {m n k a h : ℕ} {Q : Packing (Fin m) n n} {s e T Z : ℝ}

/-- The finite output of (7)–(12). The same layout gives the physical
phase, the signed relative error and the scan used to price the arcs. -/
structure WideBlock (Q : Packing (Fin m) n n) (k a h : ℕ) (s e T Z : ℝ) where
  ph : 0 < h
  inside : a + h ≤ k
  buffer : (a : ℝ) + h + 1 ≤ k
  holes : holeArea Q (rows a h) ≤ s
  D : Band Q
  top : D.u + 1 ≤ k
  K : ℝ
  control : Control D K h s T Z
  L : Layout n (h + h)
  physical : L.Matches Q a h D.col D.τ D.phaseError
  selected : ∀ j < n, ∀ r ≤ h + h, ∃ i ∈ D.tiles j, L.q (j + 1) r = Q.tile i
  margin : L.m = 12 * s
  size : L.B = 9 * s
  bounds : Bounds L D.τ D.phaseError Z T Z (pitchBudget s T Z) (faceBudget s e T Z)
  maximum : ∀ i, L.F.ε i ≤ e + 2 * (Z + 90 * s ^ 2)
  weights : Weighted L ph (mean D h) s T Z
  r : ℕ → ℝ
  relative : Relative D L ph r s (relativeBudget h e T Z)
  trim : trimming L ph ≤ trimBudget h s e Z

theorem WideBlock.original (B : WideBlock Q k a h s e T Z)
    {p : ℕ} {P : Packing (Fin p) n k} (ext : SquareExtension P Q)
    {j : ℕ} {i : Fin m} (hi : i ∈ B.D.tiles j) : ∃ v, Q.tile i = P.tile v := by
  rcases ext.tiles i with h | ⟨_, out⟩
  · exact h
  have high := (B.D.mem.mp hi).1.2
  exact ((out _ (Q.tile i).center_mem_openTile).not_ge (high.trans B.top)).elim

theorem WideBlock.selected_original (B : WideBlock Q k a h s e T Z)
    {p : ℕ} {P : Packing (Fin p) n k} (ext : SquareExtension P Q)
    {j r : ℕ} (hj : j < n) (hr : r ≤ h + h) : ∃ v, B.L.q (j + 1) r = P.tile v := by
  obtain ⟨i, hi, eq⟩ := B.selected j hj r hr
  rw [eq]
  exact B.original ext hi

namespace WideBlock

variable (B : WideBlock Q k a h s e T Z)

theorem squares_sum : (∑ j ∈ Finset.range n, squares B.D j) ≤ Z :=
  (Finset.sum_le_sum fun _ hj => squares_le B.D (Finset.mem_range.mp hj)).trans
    B.control.weighted

theorem signed_row {j r : ℕ} (hj : j < n) (hr : r ≤ h + h) :
    |(B.L.q (j + 1) r).signedAngle - tilt B.L B.ph j| ≤ B.r j := by
  obtain ⟨i, hi, eq⟩ := B.selected j hj r hr
  rw [eq]
  exact B.relative.signed j hj i hi

theorem tilt_sum : (∑ j ∈ Finset.range n, |tilt B.L B.ph j|) ≤ 54 * T := by
  apply (Finset.sum_le_sum fun j hj => B.weights.bound j (Finset.mem_range.mp hj)).trans
  rw [← Finset.mul_sum]
  linarith only [B.weights.first]

/-- Total variation of the adjusted physical arcs. -/
theorem arc_length :
    (∑ j ∈ Finset.range n, |B.L.F.travel (j + 1)|) ≤ T + 6 * faceBudget s e T Z := by
  have fees := B.bounds.faces
  rw [Finset.sum_range_succ'] at fees
  have step (j) (hj : j ∈ Finset.range n) :
      |B.L.F.travel (j + 1)| ≤ B.D.τ j + 6 * B.L.F.ε (j + 1) :=
    (abs_add_le ..).trans (add_le_add (B.bounds.magnitude j (Finset.mem_range.mp hj)).le
      (B.L.F.step (j + 1)).close)
  apply (Finset.sum_le_sum step).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith only [fees, B.L.F.pos 0, B.bounds.travel]

theorem trim_nonneg : 0 ≤ trimming B.L B.ph := by
  unfold trimming Scan.trimming
  apply Finset.sum_nonneg
  intro i _
  have nn (j) : 0 ≤ (B.L.stack j).slopes (h + h) :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact mul_nonneg (by positivity : 0 ≤ 1 / (h : ℝ)) (mul_nonneg
    (mul_nonneg (by norm_num) (B.L.F.step i).pos.le) (add_nonneg (nn i) (nn (i + 1))))

end WideBlock

private theorem assemble {y : ℝ} (hy : y ∈ rows a h) (hk : y + 4 * h + 1 ≤ k)
    {D : Band Q} {K : ℝ} (lo : D.l = y - 4 * h) (up : D.u = y + 4 * h)
    (c : Control D K h s T Z) (pe : 0 < e)
    (tiny : 42 * (e + 2 * (Z + 90 * s ^ 2)) ≤ 1)
    (room : 3 + 2 * T + 6 * faceBudget s e T Z ≤ 3 * h) :
    Nonempty (WideBlock Q k a h s e T Z) := by
  let ζ := e / ((n : ℝ) + 1)
  have pz : 0 < ζ := by unfold ζ; positivity
  have eq : ((n : ℝ) + 1) * ζ = e := mul_div_cancel₀ e (by positivity)
  have ze : ζ ≤ e := (div_le_self pe.le (by simp))
  have spare : D.reserve ζ ≤ faceBudget s e T Z := by
    rw [Band.reserve, eq]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left c.fee zero_le_two)
  have travel := (D.travel_bound ζ).trans (add_le_add
    (mul_le_mul_of_nonneg_left c.total zero_le_two)
    (mul_le_mul_of_nonneg_left spare (by norm_num)))
  have ph : 0 < h := Nat.cast_pos (α := ℝ) |>.mp (by linarith [c.height])
  have inside : (a : ℝ) + h ≤ k := by linarith [hy.1]
  have piece : rows a h ⊆ Icc D.l D.u :=
    Icc_subset_Icc (by linarith [hy.2, c.height]) (by linarith [hy.1, c.height])
  have R : D.Room a h (h + h) (y - h) ζ := by
    refine ⟨by linarith [hy.2, c.height], by linarith [hy.1, c.height], pz, ?_, ?_, ?_⟩
    · intro i
      linarith only [c.allowance ζ i, ze, tiny]
    · linarith only [room, travel, lo]
    rw [Nat.cast_add]
    linarith only [room, travel, up]
  obtain ⟨S⟩ := R.select
  have rel := c.relative S ph
  have trim := c.trimming_bound S ph
  rw [eq] at rel trim
  refine ⟨ph, by exact_mod_cast inside, by linarith [hy.1],
    (holeArea_mono Q piece).trans c.holes, D,
    by linarith, K, c, S.layout, S.physical, ?_, ?_, ?_,
    S.bounds c.mag c.energy c.total c.variation c.fee spare, ?_, c.weights S ph,
    _, rel, trim⟩
  · intro j hj r hr
    exact ⟨_, S.mem j hj r hr, S.interior hj r⟩
  · change 4 * D.m = _
    rw [c.margin]; ring
  · change 3 * D.B = _
    rw [c.size]; ring
  intro i
  exact (c.allowance ζ i).trans (add_le_add ze le_rfl)

/-- All tests needed to obtain the arrays, expressed without the width. -/
structure Ready (C E H s e T Z : ℝ) : Prop where
  height : 4 ≤ H
  positive : 0 < e
  scale : 48 * s ≤ 1
  anchor : 16 * e * (C * E) ≤ 1
  motion : C * E ≤ H
  tiny : 42 * (e + 2 * (Z + 90 * s ^ 2)) ≤ 1
  room : 3 + 2 * T + 6 * faceBudget s e T Z ≤ 3 * H

/-- Every block meeting the retained heights has a single array. No
choice of a test, a cut or a clipping floor enters the exceptional set. -/
theorem wide_blocks :
    ∃ C G : ℝ, 1 ≤ C ∧ 1 ≤ G ∧
    ∀ {m n k h : ℕ} (Q : Packing (Fin m) n n) {E e : ℝ},
      let s := C * (h * e)
      let T := G * (E + s)
      let Z := G * s
      k ≤ n → Q.waste ≤ E → Ready C E h s e T Z →
      ∃ U : Set ℝ, MeasurableSet U ∧ volume U ≤ ENNReal.ofReal (24 * h + C * E / e) ∧
        (∃ F : Transport Q, ∀ y ∈ Icc (0 : ℝ) k, y ∉ U →
          tubeEnergy F y h ≤ ENNReal.ofReal s) ∧
        ∀ a : ℕ, (∃ y ∈ rows a h, y ∈ Icc (0 : ℝ) k ∧ y ∉ U) →
          Nonempty (WideBlock Q k a h s e T Z) := by
  obtain ⟨C, lc, strips⟩ := wide_strips
  obtain ⟨G, lg, columns⟩ := controlled_columns
  refine ⟨C, G, lc, lg, ?_⟩
  intro m n k h Q E e s T Z le waste ok
  have pc : 0 < C := by linarith
  have ne := (Q.waste_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans waste
  have pe := ok.positive
  have cost := mul_le_mul_of_nonneg_left waste pc.le
  obtain ⟨F, U, mu, size, kept⟩ := strips Q ok.height pe ok.scale
    ((mul_le_mul_of_nonneg_left cost (by positivity)).trans ok.anchor) (cost.trans ok.motion)
  let top := Icc ((k : ℝ) - 8 * h) (k : ℝ)
  refine ⟨U ∪ top, mu.union measurableSet_Icc, ?_, ⟨F, ?_⟩, ?_⟩
  · apply (measure_union_le ..).trans
    apply (add_le_add (size.trans (ENNReal.ofReal_le_ofReal
      (add_le_add le_rfl (div_le_div_of_nonneg_right cost pe.le)))) le_rfl).trans_eq
    rw [show volume top = ENNReal.ofReal (8 * h) by
      unfold top; rw [Real.volume_Icc, sub_sub_cancel],
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  · intro y board out
    exact (kept y ⟨board.1, board.2.trans (Nat.cast_le.mpr le)⟩
      (fun mem => out (Or.inl mem))).1
  rintro a ⟨y, hy, board, out⟩
  have yk := lt_of_not_ge fun ge => out (Or.inr (show y ∈ top from ⟨ge, board.2⟩))
  have est := (kept y ⟨board.1, board.2.trans (Nat.cast_le.mpr le)⟩
    (fun mem => out (Or.inl mem))).2
  obtain ⟨D, K, lo, up, c⟩ := columns ok.height pe
    (le_mul_of_one_le_left (by positivity) lc) ok.scale est
  have big : Control D K h s T Z :=
    { c with total := c.total.trans (mul_le_mul_of_nonneg_left (add_le_add waste le_rfl)
        (show 0 ≤ G by linarith)) }
  exact assemble hy (by linarith only [yk, ok.height]) lo up big pe ok.tiny ok.room

end SquarePacking.Deficiency.Rectangle
