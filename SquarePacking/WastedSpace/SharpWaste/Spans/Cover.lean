module

public import SquarePacking.WastedSpace.SharpWaste.Spans.Large
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Coverage by one family at all sections

For L = x³⁰ the exceptional length is O(x²³), hence smaller
than the comparison scale R = x²⁴.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging

def Covers {ι τ : Type} {tile : ι → UnitSquare} {δ : ℝ}
    (Q : τ → Tube tile δ) (s r L B : ℝ) :=
  ∀ t ∈ Icc s r, ∃ Y : Set ℝ, volume Y ≤ ENNReal.ofReal B ∧
    ∀ y ∈ Icc 0 L, y ∉ Y → ∃ i, y ∈ closedStrip (Q i) t

theorem long_family_on {C M α K J A ρ ξ D γ : ℝ} (pc : 0 < C) (pm : 0 < M)
    (pa : 0 < α) (pg : 0 < γ) (sg : γ ≤ 1 / 10) (nf : 0 ≤ ξ)
    (pr : launchPrice K J A ρ γ ≤ D) :
    ∃ B > (0 : ℝ), ∀ h δ₀ : ℝ, 0 < h → 0 < δ₀ →
    ∃ X Y : ℝ, 1 ≤ X ∧ 0 < Y ∧ ∀ x ≥ X, ∀ W ≥ Y, W ≤ x ^ 2 →
    ∀ δ : ℝ, 1 / x ^ 2 ≤ δ → δ ≤ 1 / x → 0 < δ ∧ δ ≤ δ₀ ∧ δ ≤ slopeCutoffAngle ∧
    ∀ (q : ℝ), 0 < q → 1 ≤ q * x ^ 9 →
    ∀ {n : ℕ} (P : Packing (Fin n) (q * x ^ 30) (q * x ^ 30)), P.waste ≤ C * q * x ^ 18 →
    ∀ (d : TransportDirection) {s r : ℝ}
      (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s),
    s ≤ -1 → gridPhase s = 1 → 0 ≤ r → s + 2 ≤ r →
    ∃ (S : Finset ℤ) (Q : ↥S → Tube P.pinwheelCompletion δ),
      LongGrid F r W M (1 / x ^ 6) α (1 / x ^ 3) K J A ρ ξ D h γ S Q ∧
      Covers Q s r (q * x ^ 30) (B * q * x ^ 23) := by
  obtain ⟨B,Z,pb,_,cover⟩ := retained_windows_on C M α pc pm pa
  refine ⟨B,pb,?_⟩
  intro h δ₀ ph pd
  obtain ⟨X,Y,hx,hy,launch⟩ := large_launch pg sg nf pr ph pd
  refine ⟨max X Z,Y,hx.trans (le_max_left ..),hy,?_⟩
  intro x large W wid up δ lo hi
  obtain ⟨a,b⟩ := max_le_iff.mp large
  have px := zero_lt_one.trans_le (hx.trans a)
  obtain ⟨hp,bound,small,cut,data⟩ := launch x a W wid δ lo hi
  refine ⟨hp,bound,small,?_⟩
  intro q pq enough n P cost d s r F start step nr time
  have hs : δ ≤ Real.pi / 8 := small.trans (by unfold slopeCutoffAngle; linarith [Real.pi_pos])
  obtain ⟨S,Q,g⟩ := retained_grid (by positivity) hp hs start time data F M (1 / x ^ 6) α
  refine ⟨S,Q,g,?_⟩
  intro t ht
  obtain ⟨U,size,good⟩ := cover b pq enough P cost cut small data.size up d F start step nr t ht
  refine ⟨U,size,?_⟩
  intro y hy out
  obtain ⟨z,eq,keep⟩ := good y hy out
  exact g.cover t ht y hy z eq keep

theorem long_family {C M α K J A ρ ξ D γ : ℝ} (pc : 0 < C) (pm : 0 < M)
    (pa : 0 < α) (pg : 0 < γ) (sg : γ ≤ 1 / 10) (nf : 0 ≤ ξ)
    (pr : launchPrice K J A ρ γ ≤ D) :
    ∃ B > (0 : ℝ), ∀ h δ₀ : ℝ, 0 < h → 0 < δ₀ →
    ∃ X Y : ℝ, 1 ≤ X ∧ 0 < Y ∧ ∀ x ≥ X, ∀ W ≥ Y, W ≤ x ^ 2 →
    ∀ δ : ℝ, 1 / x ^ 2 ≤ δ → δ ≤ 1 / x → 0 < δ ∧ δ ≤ δ₀ ∧ δ ≤ slopeCutoffAngle ∧
    ∀ {n : ℕ} (P : Packing (Fin n) (x ^ 30) (x ^ 30)), P.waste ≤ C * x ^ 18 →
    ∀ (d : TransportDirection) {s r : ℝ}
      (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s),
    s ≤ -1 → gridPhase s = 1 → 0 ≤ r → s + 2 ≤ r →
    ∃ (S : Finset ℤ) (Q : ↥S → Tube P.pinwheelCompletion δ),
      LongGrid F r W M (1 / x ^ 6) α (1 / x ^ 3) K J A ρ ξ D h γ S Q ∧
      Covers Q s r (x ^ 30) (B * x ^ 23) := by
  obtain ⟨B,pb,get⟩ := long_family_on pc pm pa pg sg nf pr
  refine ⟨B,pb,?_⟩
  intro h δ₀ ph pd
  obtain ⟨X,Y,hx,hy,supply⟩ := get h δ₀ ph pd
  refine ⟨X,Y,hx,hy,?_⟩
  intro x large W wid up δ lo hi
  obtain ⟨hp,bound,cut,all⟩ := supply x large W wid up δ lo hi
  have one := @all 1 one_pos (by rw [one_mul]; exact one_le_pow₀ (hx.trans large))
  rw [one_mul (x ^ 30)] at one
  simp only [mul_one] at one
  exact ⟨hp,bound,cut,@one⟩

end SquarePacking.WastedSpace.SharpWaste.Spans
