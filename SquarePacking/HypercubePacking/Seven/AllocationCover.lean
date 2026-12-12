module

public import SquarePacking.HypercubePacking.Seven.Quadratic.Allocation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Finite cover for the allocation inequality

For each grid cell in the first variable, a single integer slope must work on
the entire second axis. Only the signed integer leaf comparison and bisections
enter the certificate. The method used to find a candidate slope is immaterial.
-/

@[expose] public section

namespace SquarePacking.HypercubePacking.Seven

def allocationGrid : ℕ := 32768

/-- The signed integer polynomial at scale 10000 N⁴. -/
def allocationScaled (d : ℤ) : ℤ :=
  let N : ℤ := allocationGrid
  7071 * N ^ 4 + d * (2940 * N ^ 3 + d * (-625 * N ^ 2 + d * (550 * N - 300 * d)))

/-- The exact leaf comparison of `allocation.cpp`, at scale 10000 N⁵.
The difference of the two grid indices can be negative. -/
def allocationLeaf (x k low high : ℕ) : Prop :=
  let N : ℤ := allocationGrid
  ((x : ℤ) + 1) * 10000 * N ^ 4 + k * (N ^ 2 - (x : ℤ) ^ 2) * N ^ 3 +
    5 * (high * (10000 * N ^ 4 - allocationScaled ((x : ℤ) - high)) -
      (k : ℤ) * low * low * N ^ 3) ≤ 10077 * N ^ 5

/-- Both children contain their common endpoint. A unit interval cannot split. -/
inductive AllocationTree (x k : ℕ) : ℕ → ℕ → Prop where
  | leaf {low high} (test : allocationLeaf x k low high) : AllocationTree x k low high
  | split {low high : ℕ} (room : low + 1 < high)
      (left : AllocationTree x k low ((low + high) / 2))
      (right : AllocationTree x k ((low + high) / 2) high) : AllocationTree x k low high

/-- Finite external input. The slope is k / 10000 and is chosen before the y splits. -/
def AllocationCover : Prop :=
  ∀ x : ℕ, x < allocationGrid → ∃ k : ℕ, k ≤ 10000 * allocationGrid ∧
    AllocationTree x k 0 allocationGrid

noncomputable section

open Set

/-- Factoring the difference of the quartic gives a nonnegative cubic factor. -/
theorem allocationPolynomial_mono : MonotoneOn allocationPolynomial (Icc (-1 : ℝ) 1) := by
  intro x hx y hy hxy
  have sq (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : t ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)]
  have hsum := add_le_add hx.2 hy.2
  have hcube : (x + y) * (x ^ 2 + y ^ 2) ≤ 4 := by
    linarith only [mul_le_mul_of_nonneg_right hsum (add_nonneg (sq_nonneg x) (sq_nonneg y)),
      sq x hx, sq y hy]
  have hf : 0 ≤ 2940 - 625 * (x + y) + 550 * (x ^ 2 + x * y + y ^ 2) -
      300 * ((x + y) * (x ^ 2 + y ^ 2)) := by
    linarith only [hsum, hcube, sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
  unfold allocationPolynomial
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) hf]

theorem allocationPolynomial_mem {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    allocationPolynomial t ∈ Icc (0 : ℝ) 1 := by
  have h : (-1 : ℝ) ≤ 1 := by norm_num
  constructor
  · exact le_trans (by norm_num [allocationPolynomial])
      (allocationPolynomial_mono (left_mem_Icc.mpr h) ht ht.1)
  · exact le_trans (allocationPolynomial_mono ht (right_mem_Icc.mpr h) ht.2)
      (by norm_num [allocationPolynomial])

private def gridPoint (i : ℕ) : ℝ := (i : ℝ) / allocationGrid

private theorem grid_cell {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ∃ x : ℕ, x < allocationGrid ∧ a ∈ Icc (gridPoint x) (gridPoint (x + 1)) := by
  rcases ha.2.eq_or_lt with rfl | h
  · exact ⟨32767, by decide, by norm_num [gridPoint, allocationGrid]⟩
  let n := (allocationGrid : ℝ)
  have hn : 0 < n := by norm_num [n, allocationGrid]
  let x := ⌊a * n⌋₊
  have hlo : (x : ℝ) ≤ a * n := Nat.floor_le (mul_nonneg ha.1 hn.le)
  have hhi : a * n < (x : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlt : (x : ℝ) < allocationGrid := hlo.trans_lt (mul_lt_of_lt_one_left hn h)
  refine ⟨x, by exact_mod_cast hlt, (div_le_iff₀ hn).mpr hlo, (le_div_iff₀ hn).mpr ?_⟩
  rw [Nat.cast_add, Nat.cast_one]
  exact hhi.le

/-- Divide the integer inequality by the positive scale to recover the real bound. -/
private theorem leaf_bound {x k low high : ℕ} (test : allocationLeaf x k low high) :
    gridPoint (x + 1) + (k : ℝ) / 10000 * (1 - gridPoint x ^ 2) +
      5 * (gridPoint high * (1 - allocationPolynomial (gridPoint x - gridPoint high)) -
        (k : ℝ) / 10000 * gridPoint low ^ 2) ≤ 10077 / 10000 := by
  have h := (Int.cast_le (R := ℝ)).mpr test
  dsimp only [allocationScaled] at h
  unfold gridPoint allocationPolynomial
  push_cast at h ⊢
  norm_num [allocationGrid] at h ⊢
  linarith only [h]

/-- At a leaf we round positive factors up and squared penalties down. -/
private theorem tree_bound {x k low high : ℕ} (tree : AllocationTree x k low high)
    (htop : high ≤ allocationGrid) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hx : a ∈ Icc (gridPoint x) (gridPoint (x + 1))) (hb : b ∈ Icc (0 : ℝ) 1)
    (hy : b ∈ Icc (gridPoint low) (gridPoint high)) :
    a + (k : ℝ) / 10000 * (1 - a ^ 2) +
      5 * (b * (1 - allocationPolynomial (a - b)) - (k : ℝ) / 10000 * b ^ 2) ≤
      10077 / 10000 := by
  induction tree with
  | @leaf low high test =>
    have h0 (i : ℕ) : 0 ≤ gridPoint i := by unfold gridPoint; positivity
    have h1 : gridPoint high ≤ 1 :=
      (div_le_one (by norm_num [allocationGrid] : (0 : ℝ) < allocationGrid)).mpr
        (by exact_mod_cast htop)
    have dif : gridPoint x - gridPoint high ≤ a - b := sub_le_sub hx.1 hy.2
    have ha' : a - b ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith only [ha.1, hb.2], by linarith only [ha.2, hb.1]⟩
    have harg : gridPoint x - gridPoint high ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith only [h0 x, h1], dif.trans ha'.2⟩
    have hprod := mul_le_mul hy.2 (sub_le_sub_left (allocationPolynomial_mono harg ha' dif) 1)
      (sub_nonneg.mpr (allocationPolynomial_mem ha').2) (h0 high)
    have hk : 0 ≤ (k : ℝ) / 10000 := by positivity
    linarith only [leaf_bound test, hx.2, hprod,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 x) hx.1 2) hk,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 low) hy.1 2) hk]
  | @split low high room _ _ ihl ihr =>
    rcases le_total b (gridPoint ((low + high) / 2)) with h | h
    · exact ihl (by omega) ⟨hy.1, h⟩
    · exact ihr htop ⟨h, hy.2⟩

/-- A passing integer cover proves the allocation inequality on the closed unit square. -/
theorem allocation_of_cover : AllocationCover → AllocationTest := by
  intro cov a ha
  obtain ⟨x, hx, hcell⟩ := grid_cell ha
  obtain ⟨k, _, tree⟩ := cov x hx
  refine ⟨(k : ℝ) / 10000, by positivity, ?_⟩
  intro b hb
  exact tree_bound tree le_rfl ha hcell hb (by simpa [gridPoint, allocationGrid] using hb)

end
end SquarePacking.HypercubePacking.Seven
