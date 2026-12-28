module

public import SquarePacking.WastedSpace.SharpWaste.Typical.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pointwise energy error on the interval clipped to the board
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Typical

open Spans Charging Filter

def block (I : Set ℝ) (b : ℝ) := I.indicator (fun _ => b)

def deviation (g α b : ℝ) := |g ^ 2 - b ^ 2| + |g ^ 2 - α ^ 2|

variable {a T u v g p α η b X : ℝ}

theorem scaled_band (pa : 0 < a) (pt : 0 < T) (pu : 0 < u) (pv : 0 < v) (ph : 0 < η)
    (tiny : 36 * u ≤ a) (room : 36 * u * (T + a) ≤ v * a ^ 2)
    (ng : 0 ≤ g) (bg : g ≤ T)
    (alt : (b = a ∧ a - 9 * u ≤ p ∧ p ≤ a + u) ∨
           (b = 0 ∧ (α ≤ η ∨ (a - u ≤ α ∧ p ≤ a - 2 * u)))) :
    |g ^ 2 - b ^ 2| ≤ v * g ^ 2 + min g η ^ 2 + penalty a T u * (|g - α| + |g - p|) := by
  have pc := penalty_pos pa pt pu
  rcases alt with ⟨rfl,l,h⟩|⟨rfl,out⟩
  · exact (band_inside pa pt pu pv tiny room ng bg l h).trans
      (add_le_add (le_add_of_nonneg_right (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) pc.le))
  rw [zero_pow (by decide : 2 ≠ 0),sub_zero,abs_of_nonneg (sq_nonneg _)]
  exact (band_outside pa pt pu ph ng bg out).trans
    (add_le_add (le_add_of_nonneg_left (by positivity)) le_rfl)

theorem unscale (pa : 0 < a) (pt : 0 < T) (pu : 0 < u) (pv : 0 < v) (ph : 0 < η)
    (tiny : 36 * u ≤ a) (room : 36 * u * (T + a) ≤ v * a ^ 2)
    (hx : 1 ≤ X) (ng : 0 ≤ g) (bg : g ≤ T / X) (na : 0 ≤ α) (ba : α ≤ 1)
    (alt : (b = a / X ∧ (a - 9 * u) / X ≤ p ∧ p ≤ (a + u) / X) ∨
           (b = 0 ∧ (α ≤ η / X ∨ ((a - u) / X ≤ α ∧ p ≤ (a - 2 * u) / X)))) :
    deviation g α b ≤ v * g ^ 2 + (min g (η / X) ^ 2 +
      ((penalty a T u + T + 1) * |g - α| + penalty a T u / X * |g - p|)) := by
  have px := zero_lt_one.trans_le hx
  have pc := penalty_pos pa pt pu
  have core := scaled_band (α := α * X) (p := p * X) (b := b * X) pa pt pu pv ph tiny room
    (mul_nonneg ng px.le) ((le_div_iff₀ px).mp bg)
  simp only [div_le_iff₀ px,le_div_iff₀ px,eq_div_iff px.ne'] at alt
  have h := core (by simpa only [mul_eq_zero,px.ne',or_false] using alt)
  rw [show min (g * X) η = min g (η / X) * X by
    by_cases le : g ≤ η / X
    · rw [min_eq_left le,min_eq_left ((le_div_iff₀ px).mp le)]
    have lt := le_of_not_ge le
    rw [min_eq_right lt,min_eq_right ((div_le_iff₀ px).mp lt),div_mul_cancel₀ _ px.ne'],
    ← sub_mul,← sub_mul,abs_mul,abs_mul,abs_of_pos px,mul_pow,mul_pow,mul_pow,
    ← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg X)] at h
  have smooth : |g ^ 2 - b ^ 2| ≤ v * g ^ 2 + min g (η / X) ^ 2 +
      penalty a T u / X * (|g - α| + |g - p|) := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos px)
    field_simp
    by_contra! bad
    linarith only [h,mul_lt_mul_of_pos_right bad px]
  have raw : |g ^ 2 - α ^ 2| ≤ (T + 1) * |g - α| := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ g + α)]
    exact mul_le_mul_of_nonneg_right
      (add_le_add (bg.trans (div_le_self pt.le hx)) ba) (abs_nonneg _)
  unfold deviation
  linarith only [raw,smooth,mul_le_mul_of_nonneg_right (div_le_self pc.le hx) (abs_nonneg (g - α))]

theorem Section.pointwise {f g α p : ℝ → ℝ} {x τ l s t : ℝ}
    (h : Section f g α x a u T η τ v)
    (pa : 0 < a) (pt : 0 < T) (pu : 0 < u) (pv : 0 < v) (ph : 0 < η)
    (tiny : 36 * u ≤ a) (room : 36 * u * (T + a) ≤ v * a ^ 2) (hx : 1 ≤ x)
    (cap : ∀ t, p t ≤ (a + u) / x ^ 12)
    (inside : ∀ t ∈ Icc l s, (a - 9 * u) / x ^ 12 ≤ p t)
    (outside : ∀ t ∉ Icc l s, p t ≤ (a - 2 * u) / x ^ 12) :
    let I := Icc l s ∩ Icc 0 (x ^ 30)
    deviation (g t) (α t) (block I (a / x ^ 12) t) ≤ v * g t ^ 2 +
      (min (g t) (η / x ^ 12) ^ 2 + ((penalty a T u + T + 1) * |g t - α t| +
        penalty a T u / x ^ 12 * |g t - p t|)) := by
  intro I
  obtain ⟨nn,le,alt⟩ := h.angles t
  refine unscale pa pt pu pv ph tiny room (one_le_pow₀ hx)
    ((abs_nonneg _).trans_eq (h.signed t).symm) (h.bounded t) nn le ?_
  by_cases ht : t ∈ I
  · exact .inl ⟨indicator_of_mem ht _,inside t ht.1,cap t⟩
  refine .inr ⟨indicator_of_notMem ht _,?_⟩
  by_cases onBoard : t ∈ Icc 0 (x ^ 30)
  · exact alt.imp_right (fun b => ⟨b,outside t (fun e => ht ⟨e,onBoard⟩)⟩)
  left
  rw [h.outside t onBoard]
  positivity

end SquarePacking.WastedSpace.SharpWaste.Typical
