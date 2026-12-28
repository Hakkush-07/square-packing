module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ClearLines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two simultaneous sample sections with a distant span
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans ThreeAngles Typical FourAngles Real

/-- A principal interval on an actual section that is also clear of all
tile centers at or above the threshold. -/
def Section {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L) (δ x a r ε : ℝ)
    (j : TransportDirection) (y l s : ℝ) :=
  Clear P.tile j (√(2 * a) / 2 / x ^ 6) y ∧
  0 ≤ l ∧ l < s ∧ s ≤ L ∧ s - l ≤ L / 4 ∧
  |(s - l) / x ^ 24 - 2 * (1 - r) / a ^ 2| ≤ ε ∧
  Typical.Fits (fun t => raw P.tile (j.physical (y,t))) x a (2 * (1 - r)) ε l s ∧
  Typical.Fits (fun t => magnitude P.pinwheelCompletion δ j (y,t)) x a (2 * (1 - r)) ε l s

/-- Select the row, then a column whose outward span is separated
from the row's principal interval. Further exceptional labels of small
relative width may be excluded even after the windows are chosen. -/
def Cuts {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L) (δ x a r ε : ℝ) :=
  ∀ Y : Set ℝ, volume Y ≤ ENNReal.ofReal (L / 32) →
    ∃ y ∈ Icc (L / 8) (7 * L / 8), y ∉ Y ∧ ∃ l s, Section P δ x a r ε .horizontal y l s ∧
      ∀ X : Set ℝ, volume X ≤ ENNReal.ofReal (L / 32) →
        ∃ z ∈ Icc (L / 8) (7 * L / 8), z ∉ X ∧ (z + L / 8 ≤ l ∨ s + L / 8 ≤ z) ∧
          ∃ i j, Section P δ x a r ε .vertical z i j

/-- Both sample cuts, the six charge estimates and the binary fields
are available simultaneously. Neither the width phase law nor a bound
on the total high area near a sample line is assumed here. -/
theorem common_sections {r b ε : ℝ} (hr : 0 < r) (hu : r < 1)
    (pb : 0 < b) (sb : 4 * b ≤ √(2 * optimizer r) / 2)
    (pe : 0 < ε) (se : ε ≤ 1 / 64) :
    ∃ σ > (0 : ℝ), σ ≤ ε ∧ ∀ᶠ k : ℕ in atTop,
      let L := (k : ℝ) + r
      let x := rootScale L
      let a := optimizer r
      ∀ {n : ℕ} (P : Packing (Fin n) L L), P.UsesAtMost 3 →
        P.waste ≤ (coefficientAt r + σ) * L ^ (3 / 5 : ℝ) →
        ∃ δ, 0 < δ ∧ δ ≤ Real.pi / 8 ∧ Cuts P δ x a r ε ∧
          ∃ z : Fin n, let d := (P.tile z).inclination * L ^ (1 / 5 : ℝ)
          d ∈ Icc (√(2 * a) / 2) (2 * √(2 * a)) ∧ HighAt P (2 * a) d ∧
          ∃ ζ ∈ Ioc 0 ε, ∃ u v τ : ℝ, u ≤ a ∧
            Bundle (priced b) P δ σ r ζ d (fun j _ _ _ bill =>
            Lines P.pinwheelCompletion δ j x a r u v τ (ε / 5) bill) := by
  have pa := optimizer_pos hu
  have hm : 1 ≤ coefficientAt r + 1 := le_add_of_nonneg_left (mul_nonneg (by norm_num) pa.le)
  have supply := priced_families hr hm
    ((paired_tests (hi := 2 * √(2 * optimizer r)) (H := 2 * optimizer r)
    hr hu hm pb sb).supply_for hr (zero_lt_one.trans_le hm))
  obtain ⟨σ,ps,le,boards⟩ := intervals_with hr hu pe supply
  have clear := clear_lines (show 0 < coefficientAt r + 1 from zero_lt_one.trans_le hm)
    (show 0 < √(2 * optimizer r) / 2 by positivity) pe
  have size : Tendsto (fun k : ℕ => (k : ℝ) + r) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right hr.le) tendsto_natCast_atTop_atTop
  have length := ((tendsto_pow_atTop (by decide : 6 ≠ 0)).comp (root_grows hr)).eventually
    (eventually_ge_atTop (4 * (2 * (1 - r) / optimizer r ^ 2 + ε)))
  refine ⟨σ,ps,le,?_⟩
  filter_upwards [boards,(root_grows hr).eventually clear,
    size.eventually (eventually_ge_atTop 1),length] with k board good large scale
  intro L x a n P three low
  have hl : 0 < L := zero_lt_one.trans_le large
  have px : 0 < x := Real.rpow_pos_of_pos hl _
  obtain ⟨side,energy,_,_⟩ := root_laws large
  obtain ⟨δ,hp,hs,info,both⟩ := board P three low
  refine ⟨δ,hp,hs,?_,info⟩
  have w : P.waste ≤ (coefficientAt r + 1) * x ^ 18 := by
    rw [← show L ^ (3 / 5 : ℝ) = x ^ 18 from energy]
    exact low.trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (le.trans (by linarith))) (Real.rpow_nonneg hl.le _))
  have atLine (j) : ∃ Z : Set ℝ, volume Z ≤ ENNReal.ofReal (L / 32) ∧
      ∀ y ∈ Icc (L / 8) (7 * L / 8), y ∉ Z → ∃ l s, Section P δ x a r ε j y l s := by
    have g : ∃ X : Set ℝ, MeasurableSet X ∧ volume X ≤ ENNReal.ofReal (ε * x ^ 30) ∧
        ∀ y ∉ X, Clear P.tile j (√(2 * a) / 2 / x ^ 6) y := by
      have transfer {s : ℝ} (eq : s = x ^ 30) (Q : Packing (Fin n) s s)
          (cost : Q.waste ≤ (coefficientAt r + 1) * x ^ 18) :
          ∃ X : Set ℝ, MeasurableSet X ∧ volume X ≤ ENNReal.ofReal (ε * x ^ 30) ∧
            ∀ y ∉ X, Clear Q.tile j (√(2 * a) / 2 / x ^ 6) y := by
        subst s
        exact good Q cost j
      exact transfer side P w
    obtain ⟨X,_,cx,ok⟩ := g
    obtain ⟨Y,_,cy,get⟩ := both j
    refine ⟨X ∪ Y,(measure_union_le ..).trans ((add_le_add cx cy).trans ?_),?_⟩
    · rw [← show L = x ^ 30 from side,← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith
    intro y hy out
    obtain ⟨l,s,lo,lt,top,len,rawFit,smooth⟩ :=
      get y ⟨by linarith [hy.1],by linarith [hy.2]⟩ (fun h => out (.inr h))
    change 4 * (2 * (1 - r) / a ^ 2 + ε) ≤ x ^ 6 at scale
    refine ⟨l,s,ok y (fun h => out (.inl h)),lo,lt,top.trans side.ge,?_,len,rawFit,smooth⟩
    rw [show L = x ^ 30 from side,show x ^ 30 = x ^ 6 * x ^ 24 by ring]
    have h : (s - l) / x ^ 24 ≤ x ^ 6 / 4 := by linarith only [(abs_le.mp len).2,scale]
    linarith only [(div_le_iff₀ (by positivity : 0 < x ^ 24)).mp h]
  have choose (j) (Y : Set ℝ) (c : volume Y ≤ ENNReal.ofReal (L / 32))
      (m n : ℝ) (short : n - m ≤ L / 4) :
      ∃ y ∈ Icc (L / 8) (7 * L / 8), y ∉ Y ∧ (y + L / 8 ≤ m ∨ n + L / 8 ≤ y) ∧
        ∃ s t, Section P δ x a r ε j y s t := by
    obtain ⟨Z,cz,ok⟩ := atLine j
    have cost := (measure_union_le Y Z).trans (add_le_add c cz)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      show L / 32 + L / 32 = L / 16 by ring] at cost
    obtain ⟨y,hy,out,far⟩ := distant_span hl short _ cost
    exact ⟨y,hy,fun h => out (.inl h),far,ok y hy fun h => out (.inr h)⟩
  intro Y cy
  obtain ⟨y,hy,out,_,l,s,h⟩ := choose .horizontal Y cy 0 0 (by linarith)
  exact ⟨y,hy,out,l,s,h,fun X cx => choose .vertical X cx l s h.2.2.2.2.1⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
