module

public import SquarePacking.Piercing.Planar.Disk.Lower

/-! # Counting triangular lattice cells in an enlarged annulus -/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar.Disk

open HypercubePacking MeasureTheory Set Real Filter Topology
open scoped ENNReal

/-- Rectangular half-open cells work because every other row is shifted. -/
def lattice (s : ℝ) : Set Plane := {p | ∃ m n : ℤ, p = s • triangularPoint m n}

private def box (s : ℝ) (p : Plane) : Set Plane :=
  univ.pi (fun i => Ico (p i) (p i + ![s, s * rowSpacing] i))

private theorem volume_box {s : ℝ} (hs : 0 < s) (p : Plane) :
    volume (box s p) = ENNReal.ofReal (s ^ 2 * rowSpacing) := by
  simp [box, Real.volume_pi_Ico, Fin.prod_univ_two, ← ENNReal.ofReal_mul hs.le,
    pow_two, mul_assoc]

private theorem unique_index {i j : ℤ} {s x : ℝ} (hs : 0 < s)
    (hi : x ∈ Ico (s * i) (s * i + s)) (hj : x ∈ Ico (s * j) (s * j + s)) : i = j := by
  have f (k : ℤ) (h : x ∈ Ico (s * k) (s * k + s)) : ⌊x / s⌋ = k := by
    rw [Int.floor_eq_iff, le_div_iff₀ hs, div_lt_iff₀ hs]
    constructor <;> linarith [h.1, h.2]
  exact (f i hi).symm.trans (f j hj)

private theorem disjoint {s : ℝ} (hs : 0 < s) : (lattice s).PairwiseDisjoint (box s) := by
  rintro _ ⟨i, j, rfl⟩ _ ⟨k, n, rfl⟩ ne
  apply Set.disjoint_left.mpr
  intro z h h'
  have a := h 1 (mem_univ _)
  have b := h' 1 (mem_univ _)
  have c := h 0 (mem_univ _)
  have d := h' 0 (mem_univ _)
  simp only [triangularPoint, mem_Ico, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one] at a b c d
  have jr := mul_pos hs rowSpacing_pos
  have : j = n := unique_index (i := j) (j := n) (x := z 1) jr
    ⟨by linarith [a.1], by linarith [a.2]⟩ ⟨by linarith [b.1], by linarith [b.2]⟩
  subst n
  have : i = k := unique_index (i := i) (j := k) (x := z 0 - s * j / 2) hs
    ⟨by linarith [c.1], by linarith [c.2]⟩ ⟨by linarith [d.1], by linarith [d.2]⟩
  exact ne (by rw [this])

private theorem size {s : ℝ} (hs : s ≤ 1) {x p : Plane} (h : x ∈ box s p) :
    radius (x - p) < 2 := by
  have a := h 0 (mem_univ _)
  have b := h 1 (mem_univ _)
  simp only [mem_Ico, Matrix.cons_val_zero, Matrix.cons_val_one] at a b
  have height : s * rowSpacing ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hs rowSpacing_pos.le, rowSpacing_sq, rowSpacing_pos]
  apply (sq_lt_sq₀ (show 0 ≤ radius (x - p) from norm_nonneg _) (by norm_num)).mp
  rw [radius_sq]
  simp only [Pi.sub_apply]
  nlinarith [a.1, a.2, b.1, b.2]

def shell (s j : ℝ) := {p ∈ lattice s | j ^ 2 - 1 ≤ radius p ∧ radius p ≤ (j + 1) ^ 2 + 1}

private theorem ring_area {j : ℝ} (hj : 0 ≤ j) :
    volume.real (ball ((j + 1) ^ 2 + 3) \ ball (j ^ 2 - 3)) ≤
      π * (4 * j ^ 3 + 18 * j ^ 2 + 16 * j + 16) := by
  have h : ball (j ^ 2 - 3) ⊆ ball ((j + 1) ^ 2 + 3) :=
    fun _ h => le_trans (show radius _ ≤ j ^ 2 - 3 from h) (by linarith)
  rw [measureReal_sdiff h (measurable _) (finite _), area (by positivity)]
  have inner : π * (j ^ 4 - 6 * j ^ 2) ≤ volume.real (ball (j ^ 2 - 3)) := by
    by_cases a : 0 ≤ j ^ 2 - 3
    · rw [area a]
      linarith [pi_pos]
    have low : j ^ 4 - 6 * j ^ 2 ≤ 0 := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg j) (not_le.mp a).le]
    exact (mul_nonpos_of_nonneg_of_nonpos pi_pos.le low).trans measureReal_nonneg
  linarith only [inner]

def budget (j : ℝ) := 2 / √3 * π * (j ^ 4 + 64 * j ^ 3)

private theorem growth {j s : ℝ} (hj : 0 ≤ j) (hs : (j + 1) / (j + 2) ≤ s) :
    π * (4 * j ^ 3 + 18 * j ^ 2 + 16 * j + 16) ≤
    (budget (j + 1) - budget j) * (s ^ 2 * rowSpacing) := by
  let m := (j + 1) ^ 4 + 64 * (j + 1) ^ 3 - (j ^ 4 + 64 * j ^ 3)
  have pos : 0 ≤ m := by unfold m; ring_nf; positivity
  have h : 4 * j ^ 3 + 18 * j ^ 2 + 16 * j + 16 ≤ m * ((j + 1) / (j + 2)) ^ 2 := by
    rw [div_pow,← mul_div_assoc, le_div_iff₀ (by positivity),← sub_nonneg]
    unfold m
    ring_nf
    positivity
  calc
    _ ≤ π * (m * s ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ pi_pos.le
      exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2) pos)
    _ = _ := by unfold m budget rowSpacing; field_simp

theorem shell_bound {j s : ℝ} (hj : 0 ≤ j) (hs : (j + 1) / (j + 2) ≤ s) (one : s ≤ 1)
    (F : Finset Plane) (h : (F : Set Plane) ⊆ shell s j) :
    (F.card : ℝ) ≤ budget (j + 1) - budget j := by
  have pos : 0 < s := lt_of_lt_of_le (by positivity) hs
  have sub : (⋃ p ∈ F, box s p) ⊆ ball ((j + 1) ^ 2 + 3) \ ball (j ^ 2 - 3) := by
    refine iUnion₂_subset fun p hp x hx => ?_
    have a := size one hx
    have b := (h hp).2
    change radius x ≤ _ ∧ ¬radius x ≤ _
    constructor <;> linarith [b.1, b.2, triangle x p, reverse x p]
  apply (mul_le_mul_iff_left₀ (mul_pos (pow_pos pos 2) rowSpacing_pos)).mp
  refine le_trans ?_ ((ring_area hj).trans (growth hj hs))
  have dis : (F : Set Plane).PairwiseDisjoint (box s) :=
    fun _ ha _ hb => disjoint pos (h ha).1 (h hb).1
  have eq := measureReal_biUnion_finset (μ := volume) dis
    (fun _ _ => MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    (fun p _ => by rw [volume_box pos]; finiteness)
  have le := measureReal_mono (μ := volume) sub
    ((measure_mono sdiff_subset).trans_lt (lt_top_iff_ne_top.mpr (finite _))).ne
  rw [eq] at le
  simpa only [measureReal_def, volume_box pos,
    ENNReal.toReal_ofReal (mul_pos (pow_pos pos 2) rowSpacing_pos).le,
    Finset.sum_const, nsmul_eq_mul] using le

end SquarePacking.Piercing.Planar.Disk
