module

public import SquarePacking.WastedSpace.SharpWaste.Typical.Additional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Coupling the typical lines to near equality
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Typical

open Spans Charging Filter ThreeAngles FourAngles Topology Real

theorem sharp_surveys_with {extra : Additional} {r lo η : ℝ} (hr : 0 < r) (hu : r < 1)
    (pl : 0 < lo) (pe : 0 < η) (hi H : ℝ)
    (setup : SpanFamilies r (together (coefficientAt r + 1) lo hi H extra)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      let L := (k : ℝ) + r
      let E := L ^ (3 / 5 : ℝ)
      ∀ {n : ℕ} (P : Packing (Fin n) L L), P.waste ≤ (coefficientAt r + ε) * E →
      ∃ δ, ∀ d ∈ Icc lo hi, HighAt P H d →
        |d - √(2 * optimizer r)| < η ∧
        Bundle extra P δ ε r η d (fun j B T N bill => |B - 2 * optimizer r| < η ∧
          |N - 2 * optimizer r / 3| < η ∧ 0 ≤ N ∧
          Survey P δ j (rootScale L) r (coefficientAt r + 1) ε d B T N bill) := by
  let F := coefficientAt r
  have pf : 0 < F := mul_pos (by norm_num) (optimizer_pos hu)
  have ready := stable hu pl pe hi (2 * F + 3)
  filter_upwards [self_mem_nhdsWithin, ready.filter_mono nhdsWithin_le_nhds,
    (ge_mem_nhds zero_lt_one : Iic (1 : ℝ) ∈ 𝓝 0).filter_mono nhdsWithin_le_nhds]
    with ε pos ok small
  change 0 < ε at pos
  change ε ≤ 1 at small
  filter_upwards [setup ε pos] with k supply
  intro L E n P w
  have hl : 0 < L := by unfold L; positivity
  have p : 0 < E := Real.rpow_pos_of_pos hl _
  have le : P.waste / E ≤ F + ε := (div_le_iff₀ p).mpr w
  obtain ⟨δ,ι,i,Q,R,long,W,μ,ν,dis,law,sel,cost,both⟩ :=
    supply P (le.trans (add_le_add le_rfl small))
  refine ⟨δ,?_⟩
  intro d hd angles
  let B := fun j => normalized E (baseCost Q R long W μ j)
  let T := fun j => normalized E (peakCost Q R long W μ j)
  let N := fun j => normalized E (returnCost Q R long ν j)
  have nb (j) : 0 ≤ B j := ENNReal.toReal_nonneg
  have nt (j) : 0 ≤ T j := ENNReal.toReal_nonneg
  have nn (j) : 0 ≤ N j := ENNReal.toReal_nonneg
  have sum : B .vertical + B .horizontal + T .vertical + T .horizontal +
      N .vertical + N .horizontal ≤ 2 * F + 3 * ε :=
    normalized_six Q R long W μ ν (by positivity)
      (cost.trans (ENNReal.ofReal_le_ofReal (by linarith only [le])))
  have close : Close r η d (B .vertical) (B .horizontal) (T .vertical)
      (T .horizontal) (N .vertical) (N .horizontal) := by
    apply ok d hd _ ⟨nb _,?_⟩ _ ⟨nb _,?_⟩ _ ⟨nt _,?_⟩ _ ⟨nt _,?_⟩ _ ⟨nn _,?_⟩
      _ ⟨nn _,?_⟩ ((both .vertical).1 d hd angles).1 ((both .horizontal).1 d hd angles).1
    all_goals
      linarith only [sum,small,nb .vertical,nb .horizontal,nt .vertical,
        nt .horizontal,nn .vertical,nn .horizontal]
  have bal : balanced Q R long W μ ν r η d E := close
  obtain ⟨high,bv,bh,_,_,nv,nh⟩ := close
  refine ⟨high,ι,i,Q,R,long,W,μ,ν,dis,law,sel,cost,bal,(both .vertical).2 d hd angles,?_⟩
  intro j
  refine ⟨?_,?_,nn j,((both j).1 d hd angles).2⟩
  · cases j <;> assumption
  cases j <;> assumption

theorem sharp_surveys {r lo η : ℝ} (hr : 0 < r) (hu : r < 1)
    (pl : 0 < lo) (pe : 0 < η) (hi H : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      let L := (k : ℝ) + r
      let E := L ^ (3 / 5 : ℝ)
      ∀ {n : ℕ} (P : Packing (Fin n) L L), P.waste ≤ (coefficientAt r + ε) * E →
      ∃ δ, ∀ d ∈ Icc lo hi, HighAt P H d →
        |d - √(2 * optimizer r)| < η ∧
        Budget P δ ε (fun j B T N bill => |B - 2 * optimizer r| < η ∧
          |N - 2 * optimizer r / 3| < η ∧ 0 ≤ N ∧
          Survey P δ j (rootScale L) r (coefficientAt r + 1) ε d B T N bill) := by
  have pf : 0 < coefficientAt r := mul_pos (by norm_num) (optimizer_pos hu)
  have setup := plain_families (hi := hi) (H := H) hr hu (le_add_of_nonneg_left pf.le) pl
  filter_upwards [sharp_surveys_with hr hu pl pe hi H setup] with ε ready
  filter_upwards [ready] with k board
  intro L E n P waste
  obtain ⟨δ,check⟩ := board P waste
  refine ⟨δ,?_⟩
  intro d hd high
  have h := check d hd high
  exact ⟨h.1,h.2.budget⟩

end SquarePacking.WastedSpace.SharpWaste.Typical
