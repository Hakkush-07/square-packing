module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Basic.Real.Basic

/-! # Checking a separately concave lower bound on the eight corners of a box -/

public section

open Set

namespace SquarePacking.CubePacking.SquareSections

private theorem onInterval {f : ℝ → ℝ} {a b t : ℝ} (ht : t ∈ Icc a b)
    (hf : ConcaveOn ℝ (Icc a b) f) (h : ∀ e ∈ ({a, b} : Set ℝ), 0 ≤ f e) : 0 ≤ f t := by
  have hab := ht.1.trans ht.2
  exact (le_min (h a (by simp)) (h b (by simp))).trans
    (hf.min_le_of_mem_Icc ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ ht)

/-- The entire box is tested, including corners outside the feasible orientation region. -/
theorem nonneg_of_eight_corners {F : ℝ → ℝ → ℝ → ℝ} {b₀ b₁ c₀ c₁ h₀ h₁ : ℝ}
    (fb : ∀ c ∈ Icc c₀ c₁, ∀ h ∈ Icc h₀ h₁, ConcaveOn ℝ (Icc b₀ b₁) (fun b => F b c h))
    (fc : ∀ b ∈ Icc b₀ b₁, ∀ h ∈ Icc h₀ h₁, ConcaveOn ℝ (Icc c₀ c₁) (fun c => F b c h))
    (fh : ∀ b ∈ Icc b₀ b₁, ∀ c ∈ Icc c₀ c₁, ConcaveOn ℝ (Icc h₀ h₁) (F b c))
    (corners : ∀ b ∈ ({b₀, b₁} : Set ℝ), ∀ c ∈ ({c₀, c₁} : Set ℝ),
      ∀ h ∈ ({h₀, h₁} : Set ℝ), 0 ≤ F b c h)
    {b c h : ℝ} (hb : b ∈ Icc b₀ b₁) (hc : c ∈ Icc c₀ c₁) (hh : h ∈ Icc h₀ h₁) :
    0 ≤ F b c h := by
  have endpoints {l r : ℝ} (hlr : l ≤ r) : ({l, r} : Set ℝ) ⊆ Icc l r := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ⟨le_rfl, hlr⟩
    · rw [Set.mem_singleton_iff.mp hx]
      exact ⟨hlr, le_rfl⟩
  apply onInterval hb (fb c hc h hh)
  intro B hB
  have hBi := endpoints (hb.1.trans hb.2) hB
  apply onInterval hc (fc B hBi h hh)
  intro C hC
  exact onInterval hh (fh B hBi C (endpoints (hc.1.trans hc.2) hC)) (corners B hB C hC)

end SquarePacking.CubePacking.SquareSections
