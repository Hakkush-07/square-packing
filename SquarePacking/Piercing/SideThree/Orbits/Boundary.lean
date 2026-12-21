module

public import SquarePacking.Piercing.SideThree.Orbits.Model
import Mathlib.Tactic.Linarith

/-! # Boundary signs for small displacements

The sign of the first nonzero term decides a boundary hit. All limits
below are pointwise, so the neighbourhood may depend on the marked point.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open SquarePacking.HypercubePacking

namespace SquarePacking.Piercing.SideThree.Orbits.Motion

def Allows (x a b : ℝ) : Prop :=
  (x = 1 / 2 → a < 0 ∨ a = 0 ∧ b ≤ 0) ∧
  (x = -(1 / 2) → 0 < a ∨ a = 0 ∧ 0 ≤ b)

private theorem sign_limit {a : ℝ} {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), a + t * g t ≤ 0 → a < 0 ∨ a = 0 ∧ g 0 ≤ 0 := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · exact .of_forall fun _ _ => Or.inl h
  · by_cases hb : g 0 ≤ 0
    · exact .of_forall fun _ _ => Or.inr ⟨rfl, hb⟩
    filter_upwards [self_mem_nhdsWithin, near continuousAt_const hg (lt_of_not_ge hb)]
      with t ht hp
    change 0 < t at ht
    exact fun he => absurd (by simpa using he : t * g t ≤ 0) (mul_pos ht hp).not_ge
  · have hf : ContinuousAt (fun t => a + t * g t) 0 :=
      continuousAt_const.add (continuousAt_id.mul hg)
    filter_upwards [near continuousAt_const hf (by simpa using h : (0 : ℝ) < a + 0 * g 0)]
      with t ht
    exact fun he => absurd he ht.not_ge

theorem allows {s g : ℝ → ℝ} (hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < s t)
    (hg : ContinuousAt g 0) (x a : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), |x + s t * (a + t * g t)| ≤ 1 / 2 → Allows x a (g 0) := by
  filter_upwards [hs, sign_limit (a := a) hg, sign_limit (a := -a) hg.neg] with t pos hu hl
  intro h
  obtain ⟨l, r⟩ := abs_le.mp h
  constructor
  · intro eq
    exact hu (le_of_mul_le_mul_left (by rw [mul_zero]; linarith : s t * _ ≤ s t * 0) pos)
  · intro eq
    have d : -a + t * (-g t) ≤ 0 := by
      apply le_of_mul_le_mul_left _ pos
      linarith
    simpa using hl d

/-- An eventual implication with a factored displacement. -/
theorem allows_of_eq {s g f : ℝ → ℝ} {x a b : ℝ}
    (hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < s t)
    (hg : ContinuousAt g 0) (hg₀ : g 0 = b)
    (he : ∀ t, f t = x + s t * (a + t * g t)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), |f t| ≤ 1 / 2 → Allows x a b := by
  subst b
  exact (allows hs hg x a).mono fun t ht => by rw [he]; exact ht

end SquarePacking.Piercing.SideThree.Orbits.Motion
