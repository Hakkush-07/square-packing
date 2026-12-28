module

public import SquarePacking.WastedSpace.SharpWaste.Spans.PathEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fix the second flatness test before choosing the board

The separation scale is at most three times the inverse square
of the angle scale. The tolerance can be set after the shift.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Filter Charging Joint

def JointSlab (B m t ζ x : ℝ) :=
  ∀ {n : ℕ} {L δ : ℝ} (P : Packing (Fin n) L L), 0 ≤ L → 0 < δ →
    δ ≤ slopeCutoffAngle → 1 / x ^ 2 ≤ δ → ∀ d,
    let Q := (sectionBoard P d).pinwheelCompletion
    let q := fun z => ‖capField Q δ z‖
    let e := 1 / x ^ 6
    PairLimit q (fun z => q z ∈ Icc (3 * (t / 3) * e) (B * e) ∧ horizontalFlat Q m e (t / 3) z)
      (3 / e ^ 2) (ENNReal.ofReal (ζ * P.waste / e ^ 2))

theorem joint_slab {B t ζ : ℝ} (nb : 0 ≤ B) (pt : 0 < t) (st : t ≤ 1 / 2) (pz : 0 < ζ) :
    ∃ m : ℝ, 10 ≤ m ∧ ∀ᶠ x : ℝ in atTop, JointSlab B m t ζ x := by
  obtain ⟨H,m,e₀,ph,hm,pe,apply⟩ := separated_pairs (α := t / 3)
    (by positivity) (by linarith) nb (B := 3) (by norm_num) pz
  refine ⟨m,hm,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (2*H),
    eventually_ge_atTop (1 / e₀)] with x hx hH he
  have px := zero_lt_one.trans_le hx
  have s : 1 / x ^ 6 ≤ e₀ := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ pe).mp (he.trans (le_self_pow₀ hx (by decide)))
  intro n L δ P hl pd hd cut d
  have sh : H * (1 / x ^ 6) ≤ δ / 2 := by
    apply le_trans _ (div_le_div_of_nonneg_right cut (by norm_num : (0 : ℝ) ≤ 2))
    field_simp
    linarith only [hH,le_self_pow₀ hx (by decide : (4 : ℕ) ≠ 0)]
  intro Q q e ν D mx my ht
  exact apply (sectionBoard P d) hl pd hd (by positivity) s sh mx my ht

theorem JointSlab.pair {B m t ζ x : ℝ} (good : JointSlab B m t ζ x)
    {n : ℕ} {L s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L} {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {j : Bool} {p y a b T η ε σ : ℝ} {u g w cost : ℝ → ℝ} {S G : Set ℝ}
    (c : ComparisonLine (f j) u g w cost S G x y a b T η ε σ p (B / x ^ 6))
    (right : Bool) (flat : FlatPaths (f j) G y p m (t / 3)) (nt : 0 ≤ t)
    (cut : 1 / x ^ 2 ≤ δ) :
    pathMass (f j) G u y p right (jointPart (t * (1 / x ^ 6))) ≤
      2 * ENNReal.ofReal (1 + 4 * (B / x ^ 6)) *
        ENNReal.ofReal (ζ * P.waste / (1 / x ^ 6) ^ 2) := by
  have px : 0 < x := by linarith [c.large]
  exact c.joint_angle (B := B) right (by positivity) flat (by rw [div_eq_mul_one_div])
    (by ring_nf; exact le_rfl) (by field_simp; exact c.upper)
    (good P (c.inner.1.trans c.inner.2) c.pos c.small cut _)

end SquarePacking.WastedSpace.SharpWaste.Spans
