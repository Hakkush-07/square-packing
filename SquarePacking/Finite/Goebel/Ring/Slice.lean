module

public import SquarePacking.Finite.Goebel.Ring.Construction
import Mathlib.Tactic.Linarith

/-! # A row of equally spaced marks on a slice of a tilted square -/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel.Ring

/-- At normal displacement d the tangential displacement t gives a point
of the tile exactly when both projections lie in the closed unit interval. -/
def InSlice (d c s t : ℝ) : Prop :=
  |c * d + s * t| ≤ 1 / 2 ∧ |-s * d + c * t| ≤ 1 / 2

/-- A finite row extends far enough along the side. A centre at tangential
coordinate v misses all the retained marks of that row. -/
def MarkFree (X c s : ℝ) : Prop :=
  ∃ (v : ℝ) (n : ℕ), |v| + 1 - ρ / 2 ≤ (n + 1 : ℝ) * ρ ∧
    ∀ k : ℤ, |k| ≤ (n : ℤ) → ¬ InSlice (1 - X) c s (k * ρ - v)

/-- The first multiple of ρ at or above a given coordinate. -/
private theorem next_mark (v t : ℝ) : ∃ k : ℤ, t ≤ k * ρ - v ∧ k * ρ - v < t + ρ := by
  have pos : 0 < ρ := by linarith [rho_bounds.1]
  let y := (t + v) / ρ
  refine ⟨⌈y⌉, ?_, ?_⟩
  · linarith [(div_le_iff₀ pos).mp (Int.le_ceil ((t + v) / ρ))]
  · have e : (⌈y⌉ : ℝ) - 1 < (t + v) / ρ := sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one y)
    linarith [(lt_div_iff₀ pos).mp e]

/-- The circumscribed disk prevents a point of the slice from reaching
a deleted endpoint. -/
private theorem in_row {d c s v : ℝ} {n : ℕ} {k : ℤ}
    (unit : c ^ 2 + s ^ 2 = 1) (hd : ρ / 2 < d)
    (room : |v| + 1 - ρ / 2 ≤ (n + 1 : ℝ) * ρ)
    (hit : InSlice d c s (k * ρ - v)) : |k| ≤ (n : ℤ) := by
  let t := k * ρ - v
  have disk : d ^ 2 + t ^ 2 ≤ 1 / 2 := by
    have sq {x : ℝ} (h : |x| ≤ 1 / 2) : x ^ 2 ≤ 1 / 4 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (abs_le.mp h).1)
        (sub_nonneg.mpr (abs_le.mp h).2)]
    have eq := congrArg (fun u : ℝ => u * (d ^ 2 + t ^ 2)) unit
    change InSlice d c s t at hit
    linarith only [sq hit.1, sq hit.2, eq]
  have pos : 0 < ρ := by linarith [rho_bounds.1]
  have tang : |t| < 1 - ρ / 2 := by
    have h : t ^ 2 < 3 / 8 := by nlinarith only [disk, pos, hd, rho_sq]
    apply abs_lt.mpr
    constructor <;> nlinarith only [h, rho_bounds.2]
  have m : |(k : ℝ)| < (n + 1 : ℝ) := by
    apply lt_of_mul_lt_mul_right _ pos.le
    rw [← abs_of_pos pos, ← abs_mul, abs_of_pos pos]
    have he : (k : ℝ) * ρ = t + v := by unfold t; ring
    rw [he]
    exact (abs_add_le t v).trans_lt (by linarith)
  apply Int.lt_add_one_iff.mp
  exact_mod_cast m

/-- Under the reverse of the desired bound, the slice contains a whole
interval of length ρ starting at (s d − 1/2)/c. -/
private theorem segment {d c s t : ℝ} (hd : 0 < d) (hs : 0 < s) (sc : s ≤ c)
    (unit : c ^ 2 + s ^ 2 = 1) (wide : d + ρ * s * c ≤ (c + s) / 2)
    (low : (s * d - 1 / 2) / c ≤ t) (high : t < (s * d - 1 / 2) / c + ρ) :
    InSlice d c s t := by
  have hc := hs.trans_le sc
  have lo := (div_le_iff₀ hc).mp low
  have hi := (lt_div_iff₀ hc).mp (sub_lt_iff_lt_add.mpr high)
  have eq := congrArg (fun u : ℝ => u * d) unit
  have r : c * ρ ≤ 1 := by
    have cu : c ≤ 1 := by nlinarith only [hc, unit, sq_nonneg s]
    nlinarith only [rho_bounds.2, hc, cu]
  constructor <;> apply abs_le.mpr <;> constructor
  · apply le_of_mul_le_mul_left _ hc
    linarith only [hd, sc, eq, mul_le_mul_of_nonneg_left lo hs.le]
  · apply le_of_mul_le_mul_left _ hc
    linarith only [wide, eq, mul_lt_mul_of_pos_left hi hs]
  · linarith only [lo]
  · linarith only [hi, r]

/-- A finite mark-free slice forces the strict bound on the normal offset. -/
theorem short_slice {X c s : ℝ} (hx : X < 1 - ρ / 2) (hs : 0 < s)
    (sc : s ≤ c) (unit : c ^ 2 + s ^ 2 = 1) (free : MarkFree X c s) :
    X < 1 - (c + s) / 2 + ρ * s * c := by
  obtain ⟨v, n, room, miss⟩ := free
  obtain ⟨k, lo, hi⟩ := next_mark v ((s * (1 - X) - 1 / 2) / c)
  by_contra! bad
  have hit := segment (by linarith [rho_bounds.1] : 0 < 1 - X) hs sc unit (by linarith) lo hi
  exact miss k (in_row unit (by linarith) room hit) hit

end SquarePacking.Goebel.Ring
