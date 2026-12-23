module

public import SquarePacking.Finite.Goebel.Ring.Marks
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! # Changing the outer layer of a Göbel square

The smaller packing is unconditional under the parameter hypotheses.
The upper bounds take the mark cover and the enclosed-area inequality
as inputs. For arbitrary improvements the additional input is a bound
on the area outside the filled regions contributed by crossing tiles.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel.Ring

open Real

def original (a b : ℕ) := 2 * a * (a + 1) + b ^ 2

def enclosed (a b : ℕ) := 2 * a * (a - 1) + (b - 2) ^ 2

def gap (a b : ℕ) : ℝ := (1 + b * ρ - a) / 2

def correction (a b : ℕ) : ℕ :=
  if gap a b ≤ 3 / 8 then 4 else if gap a b ≤ 3 / 4 then 8 else 12

/-- Four rows, with a possible extra mark at each wall. -/
def marks (a b : ℕ) : ℕ :=
  if gap a b ≤ 3 / 8 then 4 * (2 * a - 1)
  else if gap a b ≤ 3 / 4 then 4 * (2 * a - 1) + 4 else 4 * (2 * a + 1)

theorem smaller {a b : ℕ} (ha : 1 ≤ a) (hb : 4 ≤ b) (bal : |(a : ℝ) - b * ρ| < 1) :
    board a b < a + 1 + b * ρ ∧
    (∃ P : Packing (Index a b) (board a b) (board a b), P.tile = placement (board a b)) ∧
    Fintype.card (Index a b) + 4 * b = original a b + 4 * a :=
  ⟨board_lt bal, construction bal, count ha hb⟩

/-- Specialization with ordinary finite indexing and the exact coordinates. -/
theorem packing668 :
    ∃ (P : Packing (Fin 668) (15 + 8 * √2) (15 + 8 * √2)) (e : Fin 668 ≃ Index 13 18),
      P.tile = placement (15 + 8 * √2) ∘ e := by
  have bal : |(13 : ℝ) - (18 : ℝ) * ρ| < 1 := by
    apply abs_lt.mpr
    constructor <;> linarith [rho_bounds]
  have h := construction (a := 13) (b := 18) (by push_cast; exact bal)
  rw [example668.2.1] at h
  obtain ⟨P, hP⟩ := h
  let e := (Fintype.equivFinOfCardEq example668.1).symm
  exact ⟨P.reindex e, e, funext fun i => congrFun hP (e i)⟩

/-- Near a core corner, the finite row is long enough even in the cases
where its two extreme marks were deleted. -/
theorem finite_row {a b : ℕ} (ha : 1 ≤ a) (bal : |(a : ℝ) - b * ρ| < 1)
    {v X c s : ℝ} (hv : 0 ≤ v) (h : v < (b - 2 : ℝ) / 2)
    (miss : ∀ k : ℤ, |k| ≤ ((if gap a b ≤ 3 / 4 then a - 1 else a : ℕ) : ℤ) →
      ¬ InSlice (1 - X) c s (k * ρ - v)) : MarkFree X c s := by
  refine ⟨v, _, ?_, miss⟩
  rw [abs_of_nonneg hv]
  have pos : 0 < ρ := by linarith [rho_bounds.1]
  have eq := congrArg (fun t : ℝ => b * t) rho_sq
  split_ifs with hz
  · rw [Nat.cast_sub ha, Nat.cast_one]
    unfold gap at hz
    linarith only [h, eq, mul_le_mul_of_nonneg_right hz pos.le]
  · linarith only [pos, h, eq, mul_lt_mul_of_pos_right (abs_lt.mp bal).1 pos]

private theorem layers {a b : ℕ} (ha : 1 ≤ a) (hb : 4 ≤ b) :
    enclosed a b + 4 * (a + b) = original a b + 4 := by
  unfold enclosed original
  have e : a - 1 + 1 = a := Nat.sub_add_cancel ha
  have f : b - 2 + 2 = b := Nat.sub_add_cancel (by omega)
  nlinarith [congrArg (fun x : ℕ => x ^ 2) f, congrArg (fun x : ℕ => a * x) e]

variable {ι : Type*} [Fintype ι] {tile : ι → UnitSquare} {a b : ℕ}

/-- The loss is at least 4(b−a) minus the correction. The other tiles
are bounded by the area enclosed by the fronts and rim. -/
theorem loss (ha : 1 ≤ a) (hb : 4 ≤ b) (cover : Cover tile (marks a b))
    {n : ℕ} (area : n ≤ enclosed a b + Fintype.card ι) :
    n + 4 * b ≤ original a b + 4 * a + correction a b := by
  have lim := cover.capacity
  have eq := layers ha hb
  unfold marks at lim
  unfold correction
  split_ifs at lim ⊢ <;> omega

theorem cutoff (ha : 1 ≤ a) (hb : 9 ≤ b) (bal : |(a : ℝ) - b * ρ| < 1)
    (cover : Cover tile (marks a b)) {n : ℕ} (area : n ≤ enclosed a b + Fintype.card ι) :
    n + 4 ≤ original a b := by
  have h := loss ha (by omega : 4 ≤ b) cover area
  have big : (9 : ℝ) ≤ b := by exact_mod_cast hb
  have d : (b : ℝ) * ρ + 5 / 2 < b := by
    nlinarith only [big, rho_bounds.2]
  have ab : a + 1 < b := by
    exact_mod_cast (show (a : ℝ) + 1 < b by linarith [(abs_lt.mp bal).2])
  unfold correction gap at h
  split_ifs at h with h₁ h₂
  · omega
  · have k : a + 2 < b := by
      exact_mod_cast (show (a : ℝ) + 2 < b by linarith)
    omega
  · have k : a + 3 < b := by
      exact_mod_cast (show (a : ℝ) + 3 < b by linarith)
    omega

private theorem small_gap : gap 13 18 ≤ 3 / 8 := by
  unfold gap
  push_cast
  linarith [rho_bounds.2]

theorem at688 (cover : Cover tile (marks 13 18)) {n : ℕ}
    (area : n ≤ enclosed 13 18 + Fintype.card ι) : Fintype.card ι ≤ 104 ∧ n ≤ 672 := by
  have h := cover.capacity
  rw [marks, ite_eq_left small_gap] at h
  unfold enclosed at area
  omega

/-- Total exterior neighbourhood budget for absent straight rim, corner
rim and staircase-front positions, respectively. -/
def budget (r p t : ℕ) : ℝ :=
  (√2 + π) * r + (2 * √2 + 3 * π / 2) * p + (2 * √2 + 3 * π / 2 - 2) * t

theorem vacancies (ha : 1 ≤ a) (hb : 4 ≤ b) (cover : Cover tile (marks a b))
    {r p t : ℕ} (outside : (original a b : ℝ) ≤ (enclosed a b : ℝ) + Fintype.card ι +
      budget r p t) :
    4 * (b : ℝ) - 4 * a - correction a b ≤ budget r p t := by
  have h := loss ha hb cover (le_refl (enclosed a b + Fintype.card ι))
  have k : (enclosed a b : ℝ) + Fintype.card ι + 4 * b ≤
      (original a b : ℝ) + 4 * a + correction a b := by exact_mod_cast h
  linarith

theorem linear_vacancies (bal : |(a : ℝ) - b * ρ| < 1) {r p t : ℕ} (hp : p ≤ 4)
    (h : 4 * (b : ℝ) - 4 * a - correction a b ≤ budget r p t) :
    (4 - 2 * √2) * b ≤ (2 * √2 + 3 * π / 2 - 2) * (r + p + t : ℝ) + 24 := by
  have k : (correction a b : ℝ) ≤ 12 := by
    unfold correction
    split_ifs <;> norm_num
  have e : (p : ℝ) ≤ 4 := by exact_mod_cast hp
  have d := (abs_lt.mp bal).2
  have lo := rho_bounds.1
  unfold ρ at lo d
  have w : √2 + π ≤ 2 * √2 + 3 * π / 2 - 2 := by linarith [pi_gt_d2]
  unfold budget at h
  linarith [mul_le_mul_of_nonneg_right w (Nat.cast_nonneg (α := ℝ) r)]

theorem vacancies688 {r p t : ℕ} (h : 16 ≤ budget r p t) :
    3 ≤ r + p + t ∧ (p = 0 → 4 ≤ r + t ∨ r = 0) := by
  have hi := rho_bounds.2
  unfold ρ at hi
  have R : √2 + π ≤ 4.56 := by linarith [pi_lt_d4]
  have P : 2 * √2 + 3 * π / 2 ≤ 7.55 := by linarith [pi_lt_d4]
  have B : (16 : ℝ) ≤ 4.56 * r + 7.55 * p + 5.55 * t := by
    unfold budget at h
    linarith only [h, mul_le_mul_of_nonneg_right R (Nat.cast_nonneg (α := ℝ) r),
      mul_le_mul_of_nonneg_right P (Nat.cast_nonneg (α := ℝ) p),
      mul_le_mul_of_nonneg_right P (Nat.cast_nonneg (α := ℝ) t)]
  have k : 1600 ≤ 456 * r + 755 * p + 555 * t := by
    exact_mod_cast (show (1600 : ℝ) ≤ 456 * r + 755 * p + 555 * t by linarith)
  omega

theorem deficit688 : (4 : ℝ) * 18 - 4 * 13 - correction 13 18 = 16 := by
  rw [correction, ite_eq_left small_gap]
  norm_num

/-- The area test and vacancy count specialized to the 688-square board. -/
theorem change688 (cover : Cover tile (marks 13 18)) {r p t : ℕ}
    (outside : (688 : ℝ) ≤ 568 + Fintype.card ι + budget r p t) :
    16 ≤ budget r p t ∧ 3 ≤ r + p + t ∧ (p = 0 → 4 ≤ r + t ∨ r = 0) := by
  have h := vacancies (by decide : 1 ≤ 13) (by decide : 4 ≤ 18) cover
    (r := r) (p := p) (t := t) (by norm_num [original, enclosed]; exact outside)
  push_cast at h
  rw [deficit688] at h
  exact ⟨h, vacancies688 h⟩

end SquarePacking.Goebel.Ring
