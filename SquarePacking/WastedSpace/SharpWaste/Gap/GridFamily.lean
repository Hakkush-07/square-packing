module

public import SquarePacking.WastedSpace.SharpWaste.Gap.GridOverlap
import Mathlib.Tactic.Linarith

/-! # Covering a chain of leaves by columns of physical boxes -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Spans

namespace CoverGrid

variable {v w : Point → ℝ} {s r : ℝ} {F : TransverseFlow v s} {G : TransverseFlow w r}
    {L γ D H W A : ℝ} {N k : ℕ} {c : ℕ → ℝ}

/-- Each column uses a reference abscissa jW. One box suffices for a
whole step in this column, even if that step skips many observations. -/
theorem family (pw : 0 < W) (nd : 0 ≤ D) (sep : 2 * H < k * D)
    (ord : Monotone c ∨ Antitone c) (J : Finset ℕ)
    (space : ∀ j ∈ J, ∀ i < N,
      D ≤ |G.position (j * W) (c (i + 1)) - G.position (j * W) (c i)|)
    (a b m : ℕ → ℕ → ℝ) (Y : ℕ → ℕ → Set ℝ) (X : ℕ → Set ℝ)
    (sub : ∀ i < N, ∀ x ∈ X i, ∃ j ∈ J, x ∈ Y j i)
    (fit : ∀ j ∈ J, ∀ i < N,
      let u := G.position (j * W) ∘ c
      let l := max 0 (min (u i) (u (i + 1)) - H)
      let h := min L (max (u i) (u (i + 1)) + H)
      let Q := returnBox (a j i) (b j i) l h (m j i)
      l + 2 ≤ h ∧ 4 * |γ| * (h - l) ≤ m j i ∧ a j i + 2 * m j i + 3 ≤ b j i ∧
      Q ⊆ rect L L ∧ (∀ z ∈ Q, z.1 ∈ Icc (j * W - W) (j * W + 2 * W)) ∧
      MeasurableSet (Y j i) ∧ Y j i ⊆ Icc (a j i + m j i) (b j i - m j i) ∧
      (∀ x ∈ Y j i, G.position x (c i) ∈ Icc l h) ∧
      (∀ x ∈ Y j i, G.position (carryX F G (c i) (c (i + 1)) x) (c (i + 1)) ∈ Icc l h)) :
    FlightCover F G L γ (4 * ((k : ℝ) + 1)) (Finset.range N) c (fun i => c (i + 1)) X := by
  classical
  let u := fun j : ℕ => G.position (j * W) ∘ c
  let l := fun j i => max 0 (min (u j i) (u j (i + 1)) - H)
  let h := fun j i => min L (max (u j i) (u j (i + 1)) + H)
  let P := J ×ˢ Finset.range N
  let j := fun z => (Nat.pairEquiv.symm z).1
  let i := fun z => (Nat.pairEquiv.symm z).2
  let lift := fun {α : Type} (f : ℕ → ℕ → α) (z : ℕ) => f (j z) (i z)
  have mem (z : ℕ) (hz : z ∈ P.image Nat.pairEquiv) : j z ∈ J ∧ i z < N := by
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hz
    simpa only [j,i,Equiv.symm_apply_apply,P,Finset.mem_product,Finset.mem_range] using he
  have ok (z) (hz : z ∈ P.image Nat.pairEquiv) :=
    fit _ (mem z hz).1 _ (mem z hz).2
  refine ⟨P.image Nat.pairEquiv,i,lift a,lift b,lift l,lift h,lift m,lift Y,
    fun z hz => Finset.mem_range.mpr (mem z hz).2,?_,fun z hz => (ok z hz).1,
    fun z hz => (ok z hz).2.1,fun z hz => (ok z hz).2.2.1,fun z hz => (ok z hz).2.2.2.1,
    ?_,fun z hz => (ok z hz).2.2.2.2.2.1,fun z hz => (ok z hz).2.2.2.2.2.2.1,
    fun z hz => (ok z hz).2.2.2.2.2.2.2.1,fun z hz => (ok z hz).2.2.2.2.2.2.2.2⟩
  · intro t ht x hx
    obtain ⟨q,hq,hy⟩ := sub _ (Finset.mem_range.mp ht) _ hx
    refine ⟨Nat.pairEquiv (q,t),Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hq,ht⟩),?_⟩
    simpa only [lift,j,i,Equiv.symm_apply_apply,true_and] using hy
  intro z
  rw [Finset.sum_image Nat.pairEquiv.injective.injOn,Finset.sum_product]
  simp only [lift,j,i,Equiv.symm_apply_apply]
  apply horizontal pw (by positivity) z.1
  · intro q hq
    have up := (G.strictMono_position (q * W)).monotone
    apply vertical (u := u q) (ord.imp up.comp up.comp_antitone) nd (space q hq) sep z.2
    · intro t _
      rw [indicator_apply]
      split <;> norm_num
    intro t _ nz
    have loc := (of_not_not fun out => nz (indicator_of_notMem out _)).2
    exact ⟨(max_le_iff.mp loc.1).2,(le_min_iff.mp loc.2).2⟩
  intro q hq nz
  by_contra out
  apply nz
  apply Finset.sum_eq_zero
  intro t ht
  exact indicator_of_notMem
    (fun mem => out ((fit q hq t (Finset.mem_range.mp ht)).2.2.2.2.1 z mem)) _

end CoverGrid

end SquarePacking.WastedSpace.SharpWaste.Gap
