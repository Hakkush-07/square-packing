module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Buffers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two sample cuts with negligible high area in wide buffers
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans ThreeAngles Typical FourAngles Real

def SmallBuffer {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L) (x a ε B : ℝ)
    (j : TransportDirection) (y : ℝ) :=
  volume (material P (√(2 * a) / 2 / x ^ 6) ∩ {z | |transverse j z - y| ≤ B * x ^ 12}) ≤
    ENNReal.ofReal (ε * x ^ 36)

def Buffered {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L) (δ x a r ε B : ℝ) :=
  ∀ Y : Set ℝ, volume Y ≤ ENNReal.ofReal (L / 64) →
    ∃ y ∈ Icc (L / 8) (7 * L / 8), y ∉ Y ∧
      SmallBuffer P x a ε B .horizontal y ∧ ∃ l s, Section P δ x a r ε .horizontal y l s ∧
      ∀ X : Set ℝ, volume X ≤ ENNReal.ofReal (L / 64) →
        ∃ z ∈ Icc (L / 8) (7 * L / 8), z ∉ X ∧
          SmallBuffer P x a ε B .vertical z ∧ (z + L / 8 ≤ l ∨ s + L / 8 ≤ z) ∧
          ∃ i j, Section P δ x a r ε .vertical z i j

/-- The sample lines simultaneously have four-unit clearance and
negligible high area in a much wider strip. The column may be chosen
after observing the row and its principal interval. -/
theorem buffered_sections {r b ε B : ℝ} (hr : 0 < r) (hu : r < 1)
    (pb : 0 < b) (sb : 4 * b ≤ √(2 * optimizer r) / 2)
    (pB : 0 < B) (pe : 0 < ε) (se : ε ≤ 1 / 64) :
    ∃ σ > (0 : ℝ), σ ≤ ε ∧ ∀ᶠ k : ℕ in atTop,
      let L := (k : ℝ) + r
      let x := rootScale L
      let a := optimizer r
      ∀ {n : ℕ} (P : Packing (Fin n) L L), P.UsesAtMost 3 →
        P.waste ≤ (coefficientAt r + σ) * L ^ (3 / 5 : ℝ) →
        ∃ δ, 0 < δ ∧ δ ≤ Real.pi / 8 ∧ Buffered P δ x a r ε B ∧
          ∃ z : Fin n, let d := (P.tile z).inclination * L ^ (1 / 5 : ℝ)
          d ∈ Icc (√(2 * a) / 2) (2 * √(2 * a)) ∧ HighAt P (2 * a) d ∧
          ∃ ζ ∈ Ioc 0 ε, ∃ u v τ : ℝ, u ≤ a ∧
            Bundle (priced b) P δ σ r ζ d (fun j _ _ _ bill =>
            Lines P.pinwheelCompletion δ j x a r u v τ (ε / 5) bill) := by
  have pa := optimizer_pos hu
  obtain ⟨σ,ps,le,boards⟩ := common_sections hr hu pb sb pe se
  have wide := high_buffers
    (show 0 < coefficientAt r + 1 from add_pos (mul_pos (by norm_num) pa) zero_lt_one)
    (show 0 < √(2 * optimizer r) / 2 by positivity) pB pe (by norm_num : (0 : ℝ) < 1 / 64)
  have size : Tendsto (fun k : ℕ => (k : ℝ) + r) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right hr.le) tendsto_natCast_atTop_atTop
  refine ⟨σ,ps,le,?_⟩
  filter_upwards [boards,(root_grows hr).eventually wide,
    size.eventually (eventually_ge_atTop 1)] with k board ok large
  intro L x a n P three low
  obtain ⟨δ,hp,hs,choose,info⟩ := board P three low
  refine ⟨δ,hp,hs,?_,info⟩
  obtain ⟨side,energy,_,_⟩ := root_laws large
  have hl : 0 < L := zero_lt_one.trans_le large
  have w : P.waste ≤ (coefficientAt r + 1) * x ^ 18 := by
    rw [← show L ^ (3 / 5 : ℝ) = x ^ 18 from energy]
    exact low.trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (le.trans (by linarith))) (Real.rpow_nonneg hl.le _))
  have pair (j) (Y : Set ℝ) (c : volume Y ≤ ENNReal.ofReal (L / 64)) :
      ∃ Z : Set ℝ, volume Z ≤ ENNReal.ofReal (L / 32) ∧
        ∀ y ∉ Z, y ∉ Y ∧ SmallBuffer P x a ε B j y := by
    have transfer {s : ℝ} (eq : s = x ^ 30) (Q : Packing (Fin n) s s)
        (cost : Q.waste ≤ (coefficientAt r + 1) * x ^ 18) :
        ∃ X : Set ℝ, MeasurableSet X ∧ volume X ≤ ENNReal.ofReal (1 / 64 * x ^ 30) ∧
          ∀ y ∉ X, SmallBuffer Q x a ε B j y := by
      subst s
      exact ok Q cost j
    obtain ⟨X,_,cx,good⟩ := transfer side P w
    refine ⟨Y ∪ X,(measure_union_le ..).trans ((add_le_add c cx).trans ?_),?_⟩
    · rw [← show L = x ^ 30 from side,← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
    intro y out
    exact ⟨fun h => out (.inl h),good y fun h => out (.inr h)⟩
  intro Y cy
  obtain ⟨U,cu,gu⟩ := pair .horizontal Y cy
  obtain ⟨y,hy,out,l,s,row,next⟩ := choose U cu
  refine ⟨y,hy,(gu _ out).1,(gu _ out).2,l,s,row,?_⟩
  intro X cx
  obtain ⟨V,cv,gv⟩ := pair .vertical X cx
  obtain ⟨z,hz,out',far,col⟩ := next V cv
  exact ⟨z,hz,(gv _ out').1,(gv _ out').2,far,col⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
