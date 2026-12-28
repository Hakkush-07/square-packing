module

public import SquarePacking.WastedSpace.BelowInteger.Construction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scales of the end construction

The stack slope is t⁴ and the band width is S. Write p = (S t⁵)^(-1/4).
The three small quantities t, p and t/p control the rounding, number
of steps and accumulated change of inclination.
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace SquarePacking.WastedSpace.BelowInteger

open Block

def layer (S t p : ℝ) := S * t * p
def margin (S t p : ℝ) := 4 * layer S t p * t ^ 2
def reference (S t : ℝ) := S * t ^ 2
def firstSlope (t : ℝ) := Real.sqrt 2 * t ^ 2

variable {ι : Type*} {l : Filter ι} {S t p g : ι → ℝ}

/-- The size relation is exact even with the rounded band width. -/
structure Scales (l : Filter ι) (S t p : ι → ℝ) : Prop where
  small : Tendsto t l (𝓝 0)
  many : Tendsto p l (𝓝 0)
  drift : Tendsto (fun i => t i / p i) l (𝓝 0)
  sizes : ∀ᶠ i in l, 0 < S i ∧ 0 < t i ∧ 0 < p i ∧ S i * t i ^ 5 * p i ^ 4 = 1

theorem uniform_on {α : Type*} (D : ι → Set α) (f : ι → α) {P : ι → α → Prop}
    (start : ∀ᶠ i in l, f i ∈ D i)
    (test : ∀ x : ι → α, (∀ᶠ i in l, x i ∈ D i) → ∀ᶠ i in l, P i (x i)) :
    ∀ᶠ i in l, ∀ y ∈ D i, P i y := by
  classical
  have select (i : ι) : ∃ a, (f i ∈ D i → a ∈ D i) ∧ (P i a → ∀ y ∈ D i, P i y) := by
    by_cases yes : ∀ y ∈ D i, P i y
    · exact ⟨f i,id,fun _ => yes⟩
    push Not at yes
    obtain ⟨a,ha,h⟩ := yes
    exact ⟨a,fun _ => ha,fun e => (h e).elim⟩
  choose x hx using select
  exact (test x (start.mono fun i hi => (hx i).1 hi)).mono fun i hi => (hx i).2 hi

theorem Scales.inv_height (h : Scales l S t p) :
    Tendsto (fun i => 1 / (layer (S i) (t i) (p i) * t i ^ 4)) l (𝓝 0) := by
  have u : Tendsto (fun i => p i ^ 3) l (𝓝 0) := by simpa using h.many.pow 3
  apply u.congr'
  filter_upwards [h.sizes] with i hs
  obtain ⟨s,a,b,eq⟩ := hs
  unfold layer
  rw [eq_div_iff (by positivity)]
  linarith only [eq]

theorem Scales.inv_layer (h : Scales l S t p) :
    Tendsto (fun i => 1 / layer (S i) (t i) (p i)) l (𝓝 0) := by
  have u := h.inv_height.mul (h.small.pow 4)
  rw [zero_mul] at u
  apply u.congr'
  filter_upwards [h.sizes] with i hs
  obtain ⟨s,a,b,_⟩ := hs
  simp only [layer]
  field_simp

theorem Scales.relative (h : Scales l S t p) {χ : ι → ℝ}
    (ends : ∀ᶠ i in l, χ i ∈ Icc (layer (S i) (t i) (p i)) (layer (S i) (t i) (p i) + 1)) :
    Tendsto (fun i => χ i / layer (S i) (t i) (p i)) l (𝓝 1) := by
  have up := (tendsto_const_nhds (x := (1 : ℝ))).add h.inv_layer
  rw [add_zero] at up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
  · filter_upwards [h.sizes,ends] with i hs he
    obtain ⟨s,a,b,_⟩ := hs
    exact (one_le_div (by unfold layer; positivity)).mpr he.1
  filter_upwards [h.sizes,ends] with i hs he
  obtain ⟨s,a,b,_⟩ := hs
  have ph : 0 < layer (S i) (t i) (p i) := by unfold layer; positivity
  have e := div_le_div_of_nonneg_right he.2 ph.le
  rw [add_div,div_self ph.ne'] at e
  exact e

/-- Uniformity in the slope comes from the advance lower bound. -/
theorem Scales.slope (h : Scales l S t p) {α : ℝ} (pa : 0 < α)
    (range : ∀ᶠ i in l, g i ∈ Icc (firstSlope (t i)) (firstSlope (t i) +
      S i / (α * layer (S i) (t i) (p i)) * (2 * t i ^ 4))) :
    Tendsto (fun i => g i / t i ^ 2) l (𝓝 (Real.sqrt 2)) := by
  have up := (tendsto_const_nhds (x := Real.sqrt 2)).add
    ((tendsto_const_nhds (x := 2 / α)).mul h.drift)
  rw [mul_zero,add_zero] at up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
  · filter_upwards [h.sizes,range] with i hs hi
    have := hs.2.1
    exact (le_div_iff₀ (by positivity)).mpr hi.1
  filter_upwards [h.sizes,range] with i hs hi
  obtain ⟨s,a,b,_⟩ := hs
  apply (div_le_div_of_nonneg_right hi.2 (sq_nonneg _)).trans_eq
  simp only [firstSlope,layer]
  field_simp

end SquarePacking.WastedSpace.BelowInteger
