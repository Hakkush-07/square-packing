module

public import SquarePacking.CubePacking.SideThree.Patch.Oblique.Certificate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Oblique inequalities for three pairs of direction cosines -/

-- The external check is an explicit hypothesis with no global instance.
set_option linter.concreteInstances false

@[expose] public section
namespace SquarePacking.CubePacking.Seventeen.Patch.Oblique
noncomputable section

structure Circle (a b : ℝ) : Prop where
  left : 0 ≤ a
  right : 0 ≤ b
  unit : a^2 + b^2 = 1

namespace Circle
variable {a b : ℝ}

theorem left_le (h : Circle a b) : a ≤ 1 := by nlinarith only [h.unit, sq_nonneg b]
theorem right_le (h : Circle a b) : b ≤ 1 := by nlinarith only [h.unit, sq_nonneg a]

theorem parameter (h : Circle a b) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, t * (1 + a) = b ∧ cosine t = a * denom t ∧ sine t = b * denom t := by
  have hp : 0 < 1 + a := by linarith only [h.left]
  refine ⟨b / (1 + a), ⟨div_nonneg h.right hp.le, (div_le_one hp).mpr (by
    linarith only [h.right_le, h.left])⟩, div_mul_cancel₀ _ hp.ne', ?_, ?_⟩
  · unfold cosine denom
    field_simp
    linear_combination -(1 + a) * h.unit
  · unfold sine denom
    field_simp
    linear_combination -b * h.unit

end Circle

theorem denom_pos (a : ℝ) : 0 < denom a := by unfold denom; positivity

variable {A B U V c s : ℝ}

private theorem signs [Certificate] (e : Bool) {a b g : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hg : g ∈ Set.Icc (0 : ℝ) 1) :
    ∃ j : ℝ, (j = -1 ∨ j = 1) ∧ 0 ≤ forward e j a b g := by
  have h : 0 ≤ forward e (-1) a b g ∨ 0 ≤ forward e 1 a b g := by
    cases e
    · exact negative a b g ha hb hg
    · exact positive a b g ha hb hg
  exact h.elim (fun t => ⟨_, .inl rfl, t⟩) (fun t => ⟨_, .inr rfl, t⟩)

theorem positive_minor [Certificate] (ab : Circle A B) (uv : Circle U V) (cs : Circle c s)
    (e : Bool) :
    ∃ j : ℝ, (j = -1 ∨ j = 1) ∧
    31 / 40 * s * U * V + 11 / 40 * U * ((if e then A * c * V else -(A * c * V)) + B * U) +
      A * (1 - (B * s + if e then B * c * U + A * V + j * (B * c * V - A * U)
        else j * (B * c * U - A * V) + (B * c * V + A * U)) / 2) ≤ (U + V) / 2 := by
  obtain ⟨a, ha, _, hA, hB⟩ := ab.parameter
  obtain ⟨b, hb, _, hU, hV⟩ := uv.parameter
  obtain ⟨g, hg, _, hc, hs⟩ := cs.parameter
  obtain ⟨j, hj, ok⟩ := signs e ha hb hg
  refine ⟨j, hj, ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (denom a)^2 * (denom b)^2 * denom g from
    mul_pos (mul_pos (sq_pos_of_pos (denom_pos a)) (sq_pos_of_pos (denom_pos b))) (denom_pos g))
  cases e <;> simp only [forward, Bool.false_eq_true, ↓reduceIte, hA,hB,hU,hV,hc,hs] at ok ⊢ <;>
    linarith only [ok]

private theorem order {a b : ℝ} (ab : Circle A B) (uv : Circle U V) (cs : Circle c s)
    (h : B * U < A * c * V) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (he : a * (1 + A) = B) (hf : b * (1 + U) = V) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, t * b = a := by
  have hv : B * U < A * V := h.trans_le (by
    linarith only [mul_le_mul_of_nonneg_left cs.left_le (mul_nonneg ab.left uv.right)])
  have h₁ : U ≤ A := by
    by_contra! hn
    have h₂ : V ≤ B := by nlinarith only [ab.unit, uv.unit, ab.left, ab.right, hn, uv.right]
    exact hv.not_ge ((mul_le_mul hn.le h₂ uv.right uv.left).trans_eq (mul_comm U B))
  have h₂ : B ≤ V := by nlinarith only [ab.unit, uv.unit, uv.left, h₁, uv.right, ab.right]
  have h₃ : a ≤ b := by
    apply le_of_mul_le_mul_right _ (show 0 < 1 + U by linarith only [uv.left])
    linarith only [he, hf, h₂, mul_le_mul_of_nonneg_left h₁ ha.1]
  rcases eq_or_lt_of_le hb.1 with rfl | hp
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith [ha.1]⟩
  · exact ⟨a / b, ⟨div_nonneg ha.1 hp.le, (div_le_one hp).mpr h₃⟩, div_mul_cancel₀ _ hp.ne'⟩

theorem negative_minor [Certificate] (ab : Circle A B) (uv : Circle U V) (cs : Circle c s)
    (h : B * U < A * c * V) :
    0 ≤ U+V-A-B + s*(A*B-31/40*U*V) + (B-11/40*U)*(A*c*V-B*U) := by
  obtain ⟨a, ha, he, hA, hB⟩ := ab.parameter
  obtain ⟨b, hb, hf, hU, hV⟩ := uv.parameter
  obtain ⟨g, hg, _, hc, hs⟩ := cs.parameter
  obtain ⟨t, ht, rfl⟩ := order ab uv cs h ha hb he hf
  have ok := ordered t b g ht hb hg
  have lo := mul_nonneg ab.right (sub_nonneg.mpr h.le)
  apply nonneg_of_mul_nonneg_right _ (show 0 < (denom (t * b))^2 * (denom b)^2 * denom g from
    mul_pos (mul_pos (sq_pos_of_pos (denom_pos _)) (sq_pos_of_pos (denom_pos _))) (denom_pos _))
  simp only [backward, hA, hB, hU, hV, hc, hs] at ok
  have hp := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (denom (t * b)))
    (sq_nonneg (denom b))) (denom_pos g).le) lo
  rcases ok with ok | ok <;> linarith only [ok, hp]

end

end SquarePacking.CubePacking.Seventeen.Patch.Oblique
