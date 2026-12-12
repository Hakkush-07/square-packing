module

public import SquarePacking.Piercing.Eleven.Near.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A nearly diagonal axis with the centre inside the grid -/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing.Eleven

open SquarePacking.CubePacking.TwentyTwo Near

/-- The midpoint and vertex on the nearer face cannot both be missed
unless the centre is close to the central plane. -/
private theorem central {X V g : ℝ} (hx : |X| ≤ 0.354) (hv : |V| ≤ g) (hg : g < 0.50064)
    (hm : 0.484 ^ 2 < (0.354 - |X|) ^ 2 + (|V| + g / 2) ^ 2)
    (ht : 0.497 ^ 2 < (0.354 - |X|) ^ 2 + (g - |V|) ^ 2) :
    |X| < 0.054 ∧ 0.05 < |V| := by
  have hd := sub_nonneg.mpr hx
  have h₀ : 0 ≤ |V| + g / 2 := by linarith only [abs_nonneg V, hv]
  constructor
  · by_contra! h
    have hd' := pow_le_pow_left₀ hd (by linarith : 0.354 - |X| ≤ 0.30) 2
    rcases le_total |V| 0.12 with h' | h'
    · have hb : |V| + g / 2 ≤ 0.371 := by linarith
      linarith only [hm, hd', pow_le_pow_left₀ h₀ hb 2]
    · have hb : g - |V| ≤ 0.381 := by linarith
      linarith only [ht, hd', pow_le_pow_left₀ (sub_nonneg.mpr hv) hb 2]
  · by_contra! h
    have hb : |V| + g / 2 ≤ 0.301 := by linarith
    linarith only [hm, pow_le_pow_left₀ hd (sub_le_self _ (abs_nonneg X)) 2,
      pow_le_pow_left₀ h₀ hb 2]

private theorem opposite {t t₀ V g : ℝ}
    (hg : g < 0.50064) (ht : |t| = g / 2) (ht₀ : |t₀| = g)
    (he : |V - t₀| = g - |V|) (hd : 0.251 < |V - t|) : t = -(t₀ / 2) := by
  have hab : |t| = |t₀ / 2| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), ht₀, ht]
  rcases abs_eq_abs.mp hab with h | h
  · have hsum := abs_add_le V (V - t₀)
    rw [show V + (V - t₀) = 2 * (V - t) by rw [h]; ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsum
    linarith
  · exact h

/-- The two face midpoints must have opposite t-offset to the nearer
vertex. This forces the third midpoint into the tile. -/
theorem near_inner {R : Mat} (hr : IsFrame R) {j : Axis} (hn : 0.9987 < |R 1 j|)
    {X U V g : ℝ} (hg : 0.5 < g) (hg' : g < 0.50064) (hx : |X| ≤ 0.354)
    (hu : |U| < 0.045) (hv : |V| ≤ g)
    (vertices : ∀ x t : ℝ, |x| = 0.354 → |t| = g → ¬ Inside R (X-x) U (V-t))
    {n₁ t₁ n₂ t₂ : ℝ} (hn₁ : |n₁| = g/2) (ht₁ : |t₁| = g/2)
    (hn₂ : |n₂| = g/2) (ht₂ : |t₂| = g/2)
    (m₁ : ¬Inside R (X-0.354) (U-n₁) (V-t₁)) (m₂ : ¬Inside R (X+0.354) (U-n₂) (V-t₂))
    (m₃ : t₁ = t₂ → ¬Inside R X U (V+(t₁+t₂))) : False := by
  have mid {n t z : ℝ} (he : |n| = g / 2) (hm : ¬Inside R z (U-n) (V-t)) :
      0.484 ^ 2 < z ^ 2 + (V-t) ^ 2 := by
    have hb : |U-n| ≤ 0.296 := by linarith only [abs_sub U n, he, hg', hu]
    exact lt_of_not_ge fun h => hm (tube hr hn hb h (by norm_num) (by linarith))
  have hm₁ := mid hn₁ m₁
  have hm₂ := mid hn₂ m₂
  obtain ⟨x, hx', hd⟩ := endpoint hx
  obtain ⟨t, ht, he⟩ := endpoint hv
  have ht' : 0.497 ^ 2 < (0.354 - |X|) ^ 2 + (g - |V|) ^ 2 := by
    rw [← hd, ← he, sq_abs, sq_abs]
    exact lt_of_not_ge fun h => vertices x t hx' ht
      (tube hr hn (by linarith) h (by norm_num) (by linarith))
  have hm : 0.484 ^ 2 < (0.354 - |X|) ^ 2 + (|V| + g / 2) ^ 2 := by
    rcases le_total 0 X with h | h
    · rw [abs_of_nonneg h, sub_sq_comm]
      exact hm₁.trans_le (add_le_add le_rfl (Near.sq_le (by rw [← ht₁]; exact abs_sub ..)))
    · rw [abs_of_nonpos h, sub_neg_eq_add, add_comm 0.354]
      exact hm₂.trans_le (add_le_add le_rfl (Near.sq_le (by rw [← ht₂]; exact abs_sub ..)))
  obtain ⟨hX, hV⟩ := central hx hv hg' hm ht'
  have far {z s : ℝ} (hz : |z| ≤ 0.408) (hm : 0.484 ^ 2 < z ^ 2 + (V-s) ^ 2) :
      0.251 < |V-s| := by
    by_contra! h
    linarith only [hm, Near.sq_le hz, Near.sq_le h]
  have h₁ := opposite hg' ht₁ ht he (far (by rw [abs_le]; constructor <;>
    linarith [(abs_lt.mp hX).1, (abs_lt.mp hX).2]) hm₁)
  have h₂ := opposite hg' ht₂ ht he (far (by rw [abs_le]; constructor <;>
    linarith [(abs_lt.mp hX).1, (abs_lt.mp hX).2]) hm₂)
  apply m₃ (h₁.trans h₂.symm)
  rw [show V + (t₁+t₂) = V-t by rw [h₁, h₂]; ring]
  apply tube hr hn (r := 0.497) (by linarith) _ (by norm_num) (by linarith)
  linarith only [Near.sq_le hX.le, Near.sq_le (by linarith : |V-t| ≤ 0.451)]

end SquarePacking.Piercing.Eleven
