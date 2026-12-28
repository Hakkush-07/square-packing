module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Active
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pointwise bound before integrating the transverse variable

U pays for the exceptional lateral strips.  Elsewhere the only
leading term is the jump density of a visible long contact.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {tile : ι → UnitSquare} {d : TransportDirection}
    {p : Point} {x y ρ η : ℝ} {i j : ι} {δ M U e c a b : ℝ} {G : Family tile η}
    {α : Type*} {W : Windows α} {z : α}

def holeFactor (η δ : ℝ) := δ + 64 * δ / η

private theorem constant_line
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 ≤ δ) (nm : 0 ≤ M) (bd : ∀ d p z, |rate d p z| ≤ M) (nu : 0 ≤ U)
    (ha : |a| ≤ δ)
    (cmp : ∀ i, touch tile d p x i → |signedCap δ (tile i) - a| ≤ U) :
    |lineIntegral tile δ d p x| ≤ M * (δ * emptyLength tile d p x + U) := by
  have h := line_error hd hp nm bd (x := x)
    (show p.2 ∈ side p.2 from ⟨by linarith,by linarith⟩)
    ha ha (le_refl 0) (le_refl 0) nu (fun y hy i m => by
      rw [jumpStep,ite_self]
      exact (cmp i ⟨y,hy,m⟩).trans (le_add_of_nonneg_right (spill_nn le_rfl _ _ _)))
  simpa using h

/-- Only these pairs enter a local derivative estimate. The ordinary
smooth charge supplies almost full contacts. A residual estimate may
use shorter segments when there is no competing charge. -/
structure Covered (G : Family tile η) (d : TransportDirection) (p : Point) (ρ : ℝ) : Prop where
  tilt : ∀ x ∈ side p.1, ∀ i, touch tile d p x i → (tile i).inclination ≤ η / 64
  keys : ∀ x ∈ side p.1, NormalLine tile d p ρ η x → ∀ i j,
    touch tile d p x i → touch tile d p x j → level tile d i < level tile d j →
    |level tile d j - level tile d i - 1| ≤ η / 16 → Contact.mk d i j ∈ G.keys

theorem Active.covered {τ κ : ℝ} (C : Accuracy τ ρ η κ)
    (S : Active W tile d p ρ η) (full : Complete W G ρ) : Covered G d p ρ := by
  refine ⟨S.tilt,?_⟩
  intro x hx N i j hi hj lt pitch
  exact full.all _ (N.visible C hx S hi hj lt pitch)

theorem Covered.line_bound {τ κ : ℝ} (C : Accuracy τ ρ η κ)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 ≤ δ) (nm : 0 ≤ M) (bd : ∀ d p z, |rate d p z| ≤ M)
    (S : Covered G d p ρ)
    (hx : x ∈ side p.1) (ne : 0 ≤ e) (nu : 0 ≤ U)
    (osc : ∀ i, touch tile d p x i → ∀ j, touch tile d p x j →
      |signedCap δ (tile j) - signedCap δ (tile i)| ≤ e)
    (edges : e ≤ U ∨ ∀ i, touch tile d p x i → |x - transverse tile d 1 i| ≤ 1 / 2 - ρ) :
    |lineIntegral tile δ d p x| ≤ G.lines δ d p x +
      M * (holeFactor η δ * emptyLength tile d p x + U + 2 * η * e) := by
  have nh := C.trim
  have len := length_nonneg tile d p x
  have paid := G.lines_nn δ d p x
  have cost : δ * emptyLength tile d p x + U + 2 * η * e ≤
      holeFactor η δ * emptyLength tile d p x + U + 2 * η * e := by
    unfold holeFactor
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have single (cmp : ∀ i, touch tile d p x i → ∀ j, touch tile d p x j →
      |signedCap δ (tile j) - signedCap δ (tile i)| ≤ U) :
      |lineIntegral tile δ d p x| ≤ G.lines δ d p x +
        M * (holeFactor η δ * emptyLength tile d p x + U + 2 * η * e) := by
    have ref : ∃ a : ℝ, |a| ≤ δ ∧ ∀ j, touch tile d p x j → |signedCap δ (tile j) - a| ≤ U := by
      by_cases h : ∃ i, touch tile d p x i
      · obtain ⟨i,hi⟩ := h
        exact ⟨_,abs_signedCap_le hp (tile i),cmp i hi⟩
      exact ⟨0,by simpa using hp,fun j hj => (h ⟨j,hj⟩).elim⟩
    obtain ⟨r,hr,vr⟩ := ref
    apply (constant_line hd hp nm bd nu hr vr).trans
    apply le_trans _ (le_add_of_nonneg_left paid)
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (by positivity)).trans cost) nm
  rcases edges with bad | core
  · exact single fun i hi j hj => (osc i hi j hj).trans bad
  have sm : η ≤ 1 / 100 := by linarith [C.bounds.1,C.small,C.narrow]
  let N : NormalLine tile d p ρ η x := ⟨nh,sm,C.bounds.1,S.tilt x hx,core,hd⟩
  rcases N.dichotomy with one | ⟨i,j,hi,hj,lt⟩
  · exact single fun i hi j hj => by rw [one i hi j hj,sub_self,abs_zero]; exact nu
  by_cases ok : |level tile d j - level tile d i - 1| ≤ η / 16
  · have mem : topLevel tile d i ∈ side p.2 := by
      unfold topLevel
      constructor <;> linarith [abs_le.mp (N.ordered hi hj lt).2.1]
    have val := line_error hd hp nm bd mem (abs_signedCap_le hp (tile i))
      (abs_signedCap_le hp (tile j)) nh.le ne nu (N.model hi hj lt ne nu (osc i hi j hj))
    have key := S.keys x hx N i j hi hj lt ok
    have edge : x ∈ edgeInterval tile d i := by
      constructor <;> linarith [abs_le.mp (N.core i hi), C.split]
    exact val.trans (add_le_add (Family.pays key edge) (mul_le_mul_of_nonneg_left cost nm))
  have far := N.empty hi hj lt ok
  have val := constant_line (p := p) (x := x) (d := d) hd hp nm bd hp
    (show |(0:ℝ)| ≤ δ by simpa using hp) (fun i _ => by rw [sub_zero]; exact abs_signedCap_le hp _)
  apply val.trans
  apply le_trans _ (le_add_of_nonneg_left paid)
  apply mul_le_mul_of_nonneg_left _ nm
  have slack : δ ≤ 64 * δ / η * emptyLength tile d p x := by
    rw [div_mul_eq_mul_div,le_div_iff₀ nh]
    linarith only [mul_le_mul_of_nonneg_left far hp]
  unfold holeFactor
  linarith only [slack,nu,show 0 ≤ 2 * η * e by positivity]

theorem line_bound {τ κ : ℝ} (C : Accuracy τ ρ η κ)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 ≤ δ) (nm : 0 ≤ M) (bd : ∀ d p z, |rate d p z| ≤ M)
    (S : Active W tile d p ρ η) (full : Complete W G ρ)
    (hx : x ∈ side p.1) (ne : 0 ≤ e) (nu : 0 ≤ U)
    (osc : ∀ i, touch tile d p x i → ∀ j, touch tile d p x j →
      |signedCap δ (tile j) - signedCap δ (tile i)| ≤ e)
    (edges : e ≤ U ∨ ∀ i, touch tile d p x i → |x - transverse tile d 1 i| ≤ 1 / 2 - ρ) :
    |lineIntegral tile δ d p x| ≤ G.lines δ d p x +
      M * (holeFactor η δ * emptyLength tile d p x + U + 2 * η * e) := by
  exact (S.covered C full).line_bound C hd hp nm bd hx ne nu osc edges

end SquarePacking.WastedSpace.SharpWaste.Charging
