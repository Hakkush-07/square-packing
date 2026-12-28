module

public import SquarePacking.WastedSpace.BelowInteger.Inclination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cuts between consecutive blocks

The lower part of an incoming cut can contain all the earlier bends.
It suffices to know its slope bounds and the line it follows above B.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.BelowInteger.Block

/-- Below height B the slopes range from zero to g. -/
structure Rising (X : ℝ → ℝ) (s g : ℝ) (B : ℕ) : Prop where
  slopes : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → X x ≤ X y ∧ X y - X x ≤ g * (y - x)
  line : ∀ {y : ℝ}, (B : ℝ) ≤ y → X y = s + g * y

def region (χ z : ℝ) (X Y : ℝ → ℝ) : Set Point :=
  {p | 0 < p.2 ∧ p.2 < χ + z * p.1 ∧ X p.2 < p.1 ∧ p.1 < Y p.2}

/-- A bend at B extends the upper line of the next block. -/
def ordinary (X : ℝ → ℝ) (z g : ℝ) (B P : ℕ) (y : ℝ) :=
  X y + P + pad z g + κ z g * max (y - B) 0

/-- Stop increasing the separation of the cuts after P/Z units of height. -/
def clipped (X : ℝ → ℝ) (z g : ℝ) (B P : ℕ) (y : ℝ) :=
  min (ordinary X z g B P y) (X y + P * pitch g + pad z g)

def advance (s z g : ℝ) (B P : ℕ) := s + P + pad z g - κ z g * B

variable {s g z χ y : ℝ} {B M P : ℕ} {X : ℝ → ℝ}

theorem Rising.first (s : ℝ) (hg : 0 < g) (B : ℕ) :
    Rising (fun y => s + g * y) s g B := by
  refine ⟨fun {_ _} _ h => ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_left h hg.le),?_⟩,
    fun _ => rfl⟩
  linarith

theorem Rising.lower (h : Rising X s g B) (hy : 0 ≤ y) : s + g * y ≤ X y := by
  rcases le_total (B : ℝ) y with le | le
  · exact (h.line le).ge
  have e := h.slopes hy le
  rw [h.line (le_refl (B : ℝ))] at e
  linarith [e.2]

theorem Rising.next (h : Rising X s g B) (hk : 0 < κ z g) {B' : ℕ} (le : B ≤ B') (P : ℕ) :
    Rising (ordinary X z g B P) (advance s z g B P) (g + κ z g) B' := by
  constructor
  · intro x y hx xy
    obtain ⟨a,b⟩ := h.slopes hx xy
    have lower : max (x - B) 0 ≤ max (y - B) 0 := max_le_max (by linarith) le_rfl
    have upper : max (y - B) 0 - max (x - B) 0 ≤ y - x := by
      rw [sub_le_iff_le_add]
      exact max_le (by linarith [le_max_left (x - (B : ℝ)) 0])
        (by linarith [le_max_right (x - (B : ℝ)) 0])
    unfold ordinary
    constructor <;> linarith only [a,b,mul_le_mul_of_nonneg_left lower hk.le,
      mul_le_mul_of_nonneg_left upper hk.le]
  intro y hy
  have by' : (B : ℝ) ≤ y := (Nat.cast_le.mpr le).trans hy
  unfold ordinary advance
  rw [h.line by',max_eq_left (sub_nonneg.mpr by')]
  ring

theorem clipped_eq (X : ℝ → ℝ) (B P : ℕ) (hz : 0 < z) (hg : 0 < g) (hd : 0 < d z g)
    (y : ℝ) :
    clipped X z g B P y = X y + P + pad z g +
      κ z g * min (max (y - B) 0) ((P : ℝ) / Z z g) := by
  have h : κ z g * ((P : ℝ) / Z z g) = (pitch g - 1) * P := by
    unfold κ
    rw [mul_assoc,mul_div_cancel₀ _ (Z_pos hz hg hd).ne']
  unfold clipped ordinary
  rw [mul_min_of_nonneg _ _ (bend_pos hz hg hd).le,← min_add_add_left,h]
  congr 1
  ring

/-- The same inequality proves clearance for an ordinary exit and for
the clipped exit. For an upright row n is the number of skipped columns.
For a tilted column i it is i + 1. -/
theorem clearance (hz : 0 < z) (hg : 0 < g) (hd : 0 < d z g)
    {x n : ℝ} (np : n ≤ P) (nb : n ≤ (max (y - B) 0 + 1) * Z z g + 1)
    (right : x < X y + P + g + (pitch g - 1) * n) :
    x < clipped X z g B P y := by
  have pg := sub_pos.mpr (pitch_gt hg)
  apply lt_min
  · unfold ordinary pad κ
    linarith only [right,mul_le_mul_of_nonneg_left nb pg.le]
  · linarith only [right,mul_le_mul_of_nonneg_left np pg.le,pad_ge hz hg hd]

/-- The height needed at the intercept to put the first column under
the roof. All the other columns have at least as much clearance. -/
def required (z g : ℝ) (M B : ℕ) :=
  (M * a g + B * q g) * d z g + lift z g

end SquarePacking.WastedSpace.BelowInteger.Block
