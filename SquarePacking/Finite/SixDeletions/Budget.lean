module

public import SquarePacking.Finite.StrictCover

/-! # The exact periodic wall budget and the rectangular mass identity -/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite.SixDeletions

/- These values, in billionths, are compared with the decoded data by Export.lean. -/
def scale : ℕ := 1000000000
def fixedMass : ℕ := 76183619966
def refitSaving : ℕ := 14925417
def reference : ℕ := 103587135858
def widthStep : ℕ := 4263215232
def heightStep : ℕ := 7336785932
def reductions : List ℕ := [101, 101, 109, 105, 92, 74]
def cornerTarget : ℕ := 999970000
def supplement : ℕ := 32000
def capDensity : ℕ := 26721540

theorem refund : reductions.sum = 582 := by decide

theorem period_identity :
    widthStep + heightStep = 2 * reductions.sum + 116 * (scale / 10) := by decide

/-- The fixed ends include both lines at depth 6. Thus the first partial
cycle of line indices starts at 71, whereas the interval cycles start at 70.
The lists record multiplicities, so we may group the two ends together. -/
def fixedRows : List ℕ := List.range 61 ++ List.range' 71 9 ++ List.range' 80 61
def fixedCols : List ℕ := List.range 60 ++ List.range' 80 60
def period : List ℕ := List.range' 70 10

def cycles : ℕ → List ℕ
  | 0 => []
  | n + 1 => cycles n ++ period

def arraySum (A : ℕ → ℕ → ℕ) (rows cols : List ℕ) : ℕ :=
  (rows.map fun i => (cols.map (A i)).sum).sum

private theorem rows_append (A : ℕ → ℕ → ℕ) (u v w : List ℕ) :
    arraySum A (u ++ v) w = arraySum A u w + arraySum A v w := by
  simp [arraySum]

private theorem cols_append (A : ℕ → ℕ → ℕ) (u v w : List ℕ) :
    arraySum A u (v ++ w) = arraySum A u v + arraySum A u w := by
  induction u with
  | nil => simp [arraySum]
  | cons i u ih =>
    simp only [arraySum, List.map_cons, List.sum_cons, List.map_append, List.sum_append] at ih ⊢
    omega

private theorem repeat_rows (A : ℕ → ℕ → ℕ) (n : ℕ) (w : List ℕ) :
    arraySum A (cycles n) w = n * arraySum A period w := by
  induction n with
  | zero => simp [cycles, arraySum]
  | succ n ih => rw [cycles, rows_append, ih, Nat.succ_mul]

private theorem repeat_cols (A : ℕ → ℕ → ℕ) (u : List ℕ) (n : ℕ) :
    arraySum A u (cycles n) = n * arraySum A u period := by
  induction n with
  | zero => simp [cycles, arraySum]
  | succ n ih => rw [cycles, cols_append, ih, Nat.succ_mul]

/-- Only finite sums of the original array enter the line accounting.
The corner replacements save the same amount on each of the four blocks. -/
structure LineTotals where
  seed : ℕ → ℕ → ℕ
  fixed : arraySum seed fixedRows fixedCols = fixedMass
  width : arraySum seed fixedRows period = widthStep
  height : arraySum seed period fixedCols = heightStep
  mixed : arraySum seed period period = 0

def LineTotals.horizontal (L : LineTotals) (a b : ℕ) : ℝ :=
  (arraySum L.seed (fixedRows ++ cycles (b - 13)) (fixedCols ++ cycles (a - 12)) : ℝ) -
    4 * refitSaving

theorem LineTotals.affine (L : LineTotals) {a b : ℕ} (ha : 14 ≤ a) (hb : 14 ≤ b) :
    L.horizontal a b = reference + (a - 15 : ℝ) * widthStep + (b - 15 : ℝ) * heightStep := by
  rw [horizontal, rows_append, cols_append, repeat_rows, cols_append, repeat_cols, repeat_cols,
    L.fixed, L.width, L.height, L.mixed]
  push_cast [Nat.cast_sub (show 12 ≤ a by omega), Nat.cast_sub (show 13 ≤ b by omega)]
  norm_num [reference, fixedMass, refitSaving, widthStep, heightStep]
  ring

/-- There are `b - 13` corrected lines in the horizontal array. Each loses
one six-term block at either end. The transpose contributes independently. -/
def LineTotals.lines (L : LineTotals) (a b : ℕ) : ℝ :=
  L.horizontal a b - 2 * reductions.sum * (b - 13 : ℝ) +
  (L.horizontal b a - 2 * reductions.sum * (a - 13 : ℝ))

theorem LineTotals.mass_identity (L : LineTotals) {a b : ℕ} (ha : 14 ≤ a) (hb : 14 ≤ b) :
    L.lines a b + scale * ((a - 2 * 5.8 : ℝ) * (b - 2 * 5.8 : ℝ)) +
      4 * supplement * (7.6 : ℝ) ^ 2 = scale * ((a : ℝ) * b - 6.258339660) := by
  rw [lines, L.affine ha hb, L.affine hb ha, refund]
  norm_num [reference, widthStep, heightStep, scale, supplement]
  ring

/-- Six slightly separated horizontal tiles force the wall cost. Here `μ`
is the part in addition to unit area density above depth 5.8. The column
can start between grid lines to avoid counting an endpoint atom twice. -/
theorem wall_budget_lower_bound (μ : Measure Point) (x : ℝ)
    (hf : μ (Icc x (x + 1) ×ˢ Ici 0) ≠ ⊤)
    (h : ∀ y : ℝ, 0 ≤ y → 1 ≤ μ.real (Icc x (x + 1) ×ˢ Icc y (y + 1)) +
      max 0 (y + 1 - 5.8)) : 5.8 ≤ μ.real (Icc x (x + 1) ×ˢ Ici 0) := by
  by_contra! hlt
  let C := Icc x (x + 1) ×ˢ Ici (0 : ℝ)
  let δ := min ((5.8 - μ.real C) / 12) (1 / 100)
  have hδ : 0 < δ := lt_min (by dsimp [C]; linarith) (by norm_num)
  have hsmall : δ ≤ 1 / 100 := min_le_right ..
  let y (i : Fin 6) := (i.val : ℝ) + (i.val + 1 : ℝ) * δ
  let B (i : Fin 6) := Icc x (x + 1) ×ˢ Icc (y i) (y i + 1)
  have hy (i : Fin 6) : 0 ≤ y i := by unfold y; positivity
  have sub (i : Fin 6) : B i ⊆ C := fun _ hp => ⟨hp.1, (hy i).trans hp.2.1⟩
  have sep (i j : Fin 6) (hij : i < j) : Disjoint (B i) (B j) := by
    have hij' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    have gap : y i + 1 < y j := by unfold y; nlinarith
    exact disjoint_left.mpr fun _ hi hj => gap.not_ge (hj.2.1.trans hi.2.2)
  have hd : Pairwise (fun i j => Disjoint (B i) (B j)) := fun i j hne =>
    (lt_or_gt_of_ne hne).elim (sep i j) fun hj => (sep j i hj).symm
  have hsum : ∑ i, μ.real (B i) ≤ μ.real C := by
    rw [← measureReal_iUnion_fintype hd (fun i => measurableSet_Icc.prod measurableSet_Icc)
      (fun i => ((measure_mono (sub i)).trans_lt hf.lt_top).ne)]
    exact measureReal_mono (iUnion_subset sub) hf
  have lower (i : Fin 6) : 1 - (if i = 5 then 0.2 + 6 * δ else 0) ≤ μ.real (B i) := by
    have hi : 1 ≤ μ.real (B i) + max 0 (y i + 1 - 5.8) := h _ (hy i)
    split
    · next he => subst i; norm_num [y, max_def] at hi; split at hi <;> linarith
    · next he =>
      have h4 : (i.val : ℝ) ≤ 4 := by exact_mod_cast (show i.val ≤ 4 by omega)
      rw [max_eq_left (by unfold y; nlinarith : y i + 1 - 5.8 ≤ 0)] at hi
      linarith
  have hh := (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => lower i)).trans hsum
  simp [Finset.sum_sub_distrib] at hh
  have : δ ≤ (5.8 - μ.real C) / 12 := min_le_left ..
  linarith

end SquarePacking.Finite.SixDeletions
