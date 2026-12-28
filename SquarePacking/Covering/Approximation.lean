module

public import SquarePacking.Covering.Certificate

/-! # Simultaneous approximation for a list of tilts

Partition one circle per active tilt. We may omit every tilt whose sine
is small enough to work for *any* spacing returned by pigeonholing.
-/

@[expose] public section
noncomputable section

open Finset

namespace SquarePacking.Covering

variable {d m : ℕ} {A : Finset Real.Angle}

/-- Number of equal intervals in one coordinate of the pigeonhole argument. -/
def bins (d : ℕ) (θ : Real.Angle) : ℕ := ⌈8 * (d : ℝ) / sine θ⌉₊

def boxes (d : ℕ) (A : Finset Real.Angle) : ℕ := ∏ θ ∈ A, bins d θ

theorem boxes_pos (hd : 0 < d) (pos : ∀ θ ∈ A, 0 < sine θ) : 0 < boxes d A := by
  apply prod_pos
  intro θ hθ
  exact Nat.ceil_pos.mpr (div_pos (by positivity) (pos _ hθ))

private def bucket (n t : ℕ) (x : ℝ) : ℕ := ⌊(n : ℝ) * Int.fract (t * x)⌋₊

private theorem bucket_lt {n : ℕ} (hn : 0 < n) (t : ℕ) (x : ℝ) :
    bucket n t x < n := by
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  exact (Nat.floor_lt (mul_nonneg pos.le (Int.fract_nonneg _))).mpr
    (mul_lt_of_lt_one_right pos (Int.fract_lt_one _))

private theorem same_bucket {i j n : ℕ} {x : ℝ} (lt : i < j)
    (eq : bucket n i x = bucket n j x) :
    ∃ z : ℤ, (n : ℝ) * |↑(j - i : ℕ) * x - z| ≤ 1 := by
  let a := i * x
  let b := j * x
  refine ⟨⌊b⌋ - ⌊a⌋, ?_⟩
  have diff : ↑(j - i : ℕ) * x - ↑(⌊b⌋ - ⌊a⌋ : ℤ) = Int.fract b - Int.fract a := by
    rw [Nat.cast_sub lt.le, Int.cast_sub]
    unfold b a
    linarith only [Int.fract_add_floor (i * x), Int.fract_add_floor (j * x)]
  have pair (t : ℕ) :
      ↑(bucket n t x) ≤ n * Int.fract (t * x) ∧
      n * Int.fract (t * x) < ↑(bucket n t x) + 1 :=
    ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (Int.fract_nonneg _)), Nat.lt_floor_add_one _⟩
  have left := pair i
  rw [eq] at left
  rw [diff, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul]
  unfold a b
  exact abs_le.mpr ⟨by linarith [pair j], by linarith [pair j]⟩

theorem simultaneous (hd : 0 < d) (pos : ∀ θ ∈ A, 0 < sine θ) :
    ∃ m : ℕ, 0 < m ∧ m ≤ boxes d A ∧ ∀ θ ∈ A, Matches d m θ := by
  classical
  let f : Fin (boxes d A + 1) → (θ : A) → Fin (bins d θ) :=
    fun t θ => ⟨bucket (bins d θ) t (cosine θ),
      bucket_lt (Nat.ceil_pos.mpr (div_pos (by positivity) (pos _ θ.property))) _ _⟩
  have size : Fintype.card ((θ : A) → Fin (bins d θ)) < Fintype.card (Fin (boxes d A + 1)) := by
    simp only [Fintype.card_pi, Fintype.card_fin]
    rw [show (∏ θ : A, bins d θ) = boxes d A from A.prod_attach (bins d)]
    exact Nat.lt_succ_self _
  obtain ⟨a, b, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f size
  obtain ⟨i, j, lt, same⟩ : ∃ i j, i < j ∧ f i = f j := by
    rcases lt_or_gt_of_ne ne with l | l
    · exact ⟨a, b, l, eq⟩
    · exact ⟨b, a, l, eq.symm⟩
  refine ⟨j.val - i.val, Nat.sub_pos_of_lt lt, (Nat.sub_le _ _).trans
    (Nat.le_of_lt_succ j.isLt), ?_⟩
  intro θ hθ
  have hit : bucket (bins d θ) i.val (cosine θ) = bucket (bins d θ) j.val (cosine θ) :=
    congrArg Fin.val (congrFun same ⟨θ, hθ⟩)
  obtain ⟨z, small⟩ := same_bucket (show i.val < j.val from lt) hit
  have width : 8 * (d : ℝ) ≤ bins d θ * sine θ :=
    (div_le_iff₀ (pos _ hθ)).mp (Nat.le_ceil _)
  left
  refine ⟨z, ?_⟩
  calc
    _ ≤ bins d θ * sine θ * |↑(j.val - i.val : ℕ) * cosine θ - z| :=
      mul_le_mul_of_nonneg_right width (abs_nonneg _)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left small (pos _ hθ).le]

/-- Uniform bound on the number of boxes needed with n active tilts. -/
def limit (d n : ℕ) : ℕ := (33 * d ^ 2) ^ (2 ^ n - 1)

private theorem limit_succ (d n : ℕ) :
    limit d (n + 1) = 33 * d ^ 2 * limit d n ^ 2 := by
  have ex : 2 ^ (n + 1) - 1 = 1 + (2 ^ n - 1) * 2 := by
    rw [pow_succ]
    have := Nat.one_le_two_pow (n := n)
    omega
  rw [limit, ex, pow_add, pow_one, pow_mul, limit]

open scoped Classical in
private theorem extend (hd : 0 < d) (pos : ∀ θ ∈ A, 0 < sine θ)
    (bound : boxes d A ≤ limit d A.card) {θ : Real.Angle} (out : θ ∉ A)
    (large : 1 < 4 * (d : ℝ) * boxes d A * sine θ) :
    0 < sine θ ∧ boxes d (insert θ A) ≤ limit d (insert θ A).card := by
  have bp := boxes_pos hd pos
  have hs : 0 < sine θ := lt_of_not_ge fun h => (not_lt_of_ge
    ((mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans zero_le_one)) large
  have width : bins d θ ≤ 33 * d ^ 2 * boxes d A := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ hs]
    push_cast
    have dp : (0 : ℝ) < d := by exact_mod_cast hd
    linarith only [dp, mul_lt_mul_of_pos_left large (show 0 < 33 * (d : ℝ) by positivity)]
  refine ⟨hs, ?_⟩
  rw [card_insert_of_notMem out, limit_succ, boxes, prod_insert out]
  calc
    _ ≤ 33 * d ^ 2 * boxes d A * boxes d A := Nat.mul_le_mul_right _ width
    _ = 33 * d ^ 2 * boxes d A ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- Choose the largest admissible sublist. Every omitted tilt works by the
small-sine criterion, including the upright orientation if it was listed. -/
theorem uniform_spacing (hd : 0 < d) (Θ : Finset Real.Angle) :
    ∃ m : ℕ, 0 < m ∧ m ≤ limit d Θ.card ∧ ∀ θ ∈ Θ, Matches d m θ := by
  classical
  let ok (A : Finset Real.Angle) :=
    (∀ θ ∈ A, 0 < sine θ) ∧ boxes d A ≤ limit d A.card
  let F := Θ.powerset.filter ok
  have empty : ∅ ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    by simp [ok, boxes, limit]⟩
  obtain ⟨A, ha, maximal⟩ := exists_max_image F card ⟨_, empty⟩
  obtain ⟨sub, pos, le⟩ := mem_filter.mp ha
  have sub' := mem_powerset.mp sub
  obtain ⟨m, hm, mb, fits⟩ := simultaneous hd pos
  have mono : limit d A.card ≤ limit d Θ.card := by
    unfold limit
    have := card_le_card sub'
    gcongr
  refine ⟨m, hm, mb.trans (le.trans mono), ?_⟩
  intro θ hθ
  by_cases h : θ ∈ A
  · exact fits _ h
  right
  have hs : 0 ≤ sine θ := abs_nonneg _
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr mb) (by positivity)) hs)
  by_contra! large
  obtain ⟨hp, bd⟩ := extend hd pos le h large
  have bigger : insert θ A ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hθ sub'), ?_, bd⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hp
    · exact pos _ hx
  have := maximal _ bigger
  rw [card_insert_of_notMem h] at this
  omega

end SquarePacking.Covering
