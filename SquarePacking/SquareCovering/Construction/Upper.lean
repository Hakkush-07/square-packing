module

public import SquarePacking.SquareCovering.Construction.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A triangular array of tilted rows completed by upright columns -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.SquareCovering.Construction

namespace Scale

variable (s : Scale)

/-- In the second piece the vertical coordinate starts at the middle cut. -/
def upper : Region := fun x y =>
  0 ≤ x ∧ x ≤ s.W + s.z * (s.D + y) ∧ s.q * x ≤ y ∧ y ≤ s.F + s.p * x

def tiltedRow (i : ℕ) : Region :=
  block s.q s.g (s.g * i + s.q * i) i (s.N + 1 - (i : ℝ)) 1

def uprightColumn (j : ℕ) : Region := fun x y =>
  x ∈ Icc (j : ℝ) (j + 1) ∧
    y ∈ Icc ((j + 1 : ℝ) * s.g + s.q * j) ((j + 1 : ℝ) * s.g + s.q * j + (s.N - 1 - (j : ℝ)))

theorem tiltedRows_cost : Build s.angles (s.N * (s.N + 3 : ℝ) / 2)
    (fun x y => ∃ i < s.N, s.tiltedRow i x y) := by
  have row (i : ℕ) (hi : i < s.N) :
      Build s.angles (s.N + 1 + -1 * (i : ℝ)) (s.tiltedRow i) := by
    have h := Build.rotated s.up s.hg s.g_sq (s.g * i + s.q * i) i
      (show 0 < s.N + 1 - i by omega) (by decide : 0 < 1)
    rw [Nat.cast_sub (by omega : i ≤ s.N + 1)] at h
    simpa [tiltedRow, sub_eq_add_neg] using h
  exact (Build.layers s.N (s.N + 1) (-1) _ row).mono (le_of_eq (by ring)) (fun _ _ h => h)

theorem uprightColumns_cost : Build s.angles (s.N * (s.N - 1 : ℝ) / 2)
    (fun x y => ∃ j < s.N - 1, s.uprightColumn j x y) := by
  have col (j : ℕ) (hj : j < s.N - 1) :
      Build s.angles (s.N - 1 + -1 * (j : ℝ)) (s.uprightColumn j) := by
    let t := (j + 1 : ℝ) * s.g + s.q * j
    have c := (Build.upright s.upright (by decide : 0 < 1)
      (show 0 < s.N - 1 - j by omega)).move j t
    rw [Nat.cast_sub hj.le, Nat.cast_sub s.hN, Nat.cast_one] at c
    refine c.mono (le_of_eq (by ring)) ?_
    rintro x y ⟨⟨a, b⟩, lo, hi⟩
    unfold t
    simp only [box, mem_Icc]
    constructor <;> constructor <;> linarith
  refine (Build.layers (s.N - 1) (s.N - 1) (-1) _ col).mono ?_ (fun _ _ h => h)
  rw [Nat.cast_sub s.hN, Nat.cast_one]
  exact le_of_eq (by ring)

private theorem tiltedRow_hit {x y : ℝ} {i : ℕ} (hi : i < s.N)
    (right : x ≤ s.W + s.z * (s.D + y)) (bound : x ≤ s.N + 3)
    (v : (y - s.q * x) / s.g ∈ Icc (i : ℝ) (i + 1)) (left : (i : ℝ) ≤ x) :
    s.tiltedRow i x y := by
  let t := (y - s.q * x) / s.g
  have u : (x + s.q * y) / s.g = s.g * x + s.q * t := by
    apply (div_eq_iff s.hg.ne').mpr
    have tv : t * s.g = y - s.q * x := div_mul_cancel₀ _ s.hg.ne'
    linarith only [congrArg (· * x) s.g_sq, congrArg (· * s.q) tv]
  refine ⟨⟨?_, ?_⟩, v⟩
  · rw [u]
    exact add_le_add (mul_le_mul_of_nonneg_left left s.hg.le)
      (mul_le_mul_of_nonneg_left v.1 s.hq.le)
  · have zx : s.z * x ≤ 2 := by
      linarith only [mul_le_mul_of_nonneg_left bound s.hz.le, s.zN', s.hz]
    have iz : s.z * (i + 1 : ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hi : (i : ℝ) + 1 ≤ s.N) s.hz.le).trans s.zN
    have tv : t ≤ i + 1 := v.2
    have high := (div_le_iff₀ s.hg).mp v.2
    have edge : x ≤ s.N - s.r + s.z * i + 3 * s.z + 2 * s.q := by
      unfold W D at right
      unfold g at high
      linarith only [right, mul_le_mul_of_nonneg_left high s.hz.le,
        mul_le_mul_of_nonneg_left iz s.hz.le, mul_le_mul_of_nonneg_left zx s.hq.le,
        mul_pos s.hz s.hr, s.zN]
    rw [u]
    unfold g
    linarith only [edge, mul_le_mul_of_nonneg_left tv s.hq.le,
      mul_le_mul_of_nonneg_left bound s.hz.le, s.zN, s.zp, s.qp, s.slack, s.hp]

theorem upper_cost : Build s.angles (s.N * (s.N + 1 : ℝ)) s.upper := by
  refine (s.tiltedRows_cost.union s.uprightColumns_cost).mono (le_of_eq (by ring)) ?_
  rintro x y ⟨hx, right, bottom, top⟩
  have bound : x ≤ s.N + 3 := s.wall right (by linarith only [top, s.step, s.hp])
  have cap : y - s.q * x ≤ s.N * s.g := by
    unfold F at top
    unfold g
    have eq : s.q = s.p - s.z := by unfold p; ring
    rw [eq]
    linarith only [top, mul_le_mul_of_nonneg_left bound s.hz.le, s.slack, s.zp, s.hp]
  obtain ⟨i, vi⟩ := grid_interval s.hN (x := (y - s.q * x) / s.g)
    ⟨div_nonneg (sub_nonneg.mpr bottom) s.hg.le, (div_le_iff₀ s.hg).mpr cap⟩
  rcases le_or_gt (i.val : ℝ) x with le | gt
  · exact Or.inl ⟨i.val, i.isLt, s.tiltedRow_hit i.isLt right bound vi le⟩
  let j := ⌊x⌋₊
  have ji : j < i.val := (Nat.floor_lt hx).mpr gt
  have lo : (j : ℝ) ≤ x := Nat.floor_le hx
  have hi : x < j + 1 := Nat.lt_floor_add_one _
  have ij : (j : ℝ) + 1 ≤ i.val := by exact_mod_cast ji
  refine Or.inr ⟨j, by have := i.isLt; omega, ⟨lo, hi.le⟩, ?_, ?_⟩
  · linarith only [(le_div_iff₀ s.hg).mp vi.1, mul_le_mul_of_nonneg_right ij s.hg.le,
      mul_le_mul_of_nonneg_left lo s.hq.le]
  · have width := mul_lt_mul_of_pos_left hi s.hp
    unfold F at top
    unfold g
    rw [show s.q = s.p - s.z by unfold p; ring]
    linarith only [width, top, s.hz, s.hr, s.hp]

end Scale

end SquarePacking.SquareCovering.Construction
