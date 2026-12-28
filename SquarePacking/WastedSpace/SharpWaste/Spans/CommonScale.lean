module

public import SquarePacking.WastedSpace.SharpWaste.Spans.ScaleChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choose both grids and both sets of restarts on the same board

The constants in the exceptional widths and areas are fixed before
the board. The angular cap may vary throughout the permitted range.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Charging Filter

variable {K J A ρ ξ γ k N M α D h δ₀ C : ℝ}

abbrev Matched {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L)
    (x s r δ M α N k K J A ρ ξ D h γ Z : ℝ) :=
  ∀ j, Family P (Joint.axis j) s r δ (x ^ 2) M (1 / x ^ 6) α (1 / x ^ 3)
    (x ^ 2) N k K J A ρ ξ D h γ (Z * x ^ 23)

def Anchors {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    (f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z) (B : ℝ) :=
  ∀ j, ∃ X : Set Point, MeasurableSet X ∧ volume X ≤
    ENNReal.ofReal (B * P.waste / (3 * x ^ 2 * (1 / x ^ 6) ^ 3)) ∧
    Anchored (f j) (eligible P (Joint.axis j) M (1 / x ^ 6) α δ k X)
      (reading P.pinwheelCompletion δ (Joint.axis j)) ∧
    ∀ z, eligible P (Joint.axis j) M (1 / x ^ 6) α δ k X z →
      TraceFit P (Joint.axis j) δ (3 * x ^ 2) α (1 / x ^ 6) z

theorem common_scale_on (pc : 0 < C) (pg : 0 < γ) (sg : γ ≤ 1 / 10) (nf : 0 ≤ ξ)
    (pn : 0 < N) (nk : 0 ≤ k) (dp : launchPrice K J A ρ γ ≤ D)
    (price : ShortPrice K J A ρ D (3 * (k + 1)) N) (scale : 3 * k ≤ D)
    (ph : 0 < h) (pd : 0 < δ₀) (pm : 10 ≤ M) (pa : 0 < α) (sa : α ≤ 1 / 4)
    (accuracy : 36 * (1 + 12 * Real.pi) * α ≤ h) :
    ∃ B Z : ℝ, 0 < B ∧ 0 < Z ∧ ∀ᶠ x : ℝ in atTop,
      ∀ δ : ℝ, 1 / x ^ 2 ≤ δ → δ ≤ 1 / x → 0 < δ ∧ δ ≤ δ₀ ∧ δ ≤ slopeCutoffAngle ∧
      ∀ (q : ℝ), 0 < q → 1 ≤ q * x ^ 9 →
      ∀ {n : ℕ} (P : Packing (Fin n) (q * x ^ 30) (q * x ^ 30)), P.waste ≤ C * q * x ^ 18 →
        ∃ s r : ℝ, s ≤ -10 ∧ q * x ^ 30 + 10 ≤ r ∧
          ∃ f : Matched P x s r δ M α N k K J A ρ ξ D h γ (Z * q), Anchors f B := by
  obtain ⟨C',_,select⟩ := direction_family
  obtain ⟨B,pb,make⟩ := select pm pa sa
  have m : 0 < M := by linarith
  obtain ⟨Z,pz,long⟩ := long_family_on pc m pa pg sg nf dp
  obtain ⟨X,Y,hx,_,supply⟩ := long h (min δ₀ h) ph (lt_min pd ph)
  refine ⟨B,Z,pb,pz,?_⟩
  filter_upwards [eventually_ge_atTop X,
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).eventually (eventually_ge_atTop Y),
    short_scale pg ph pm pa C' N k] with x large wide data
  intro δ lo hi
  have px := zero_lt_one.trans_le (hx.trans large)
  obtain ⟨hp,bound,cut,grid⟩ := supply x large (x ^ 2) wide le_rfl δ lo hi
  have hs : δ ≤ Real.pi / 8 := cut.trans (by unfold slopeCutoffAngle; linarith [Real.pi_pos])
  obtain ⟨sd,cap⟩ := le_min_iff.mp bound
  refine ⟨hp,sd,cut,?_⟩
  intro q pq enough n P low
  have hl : 0 ≤ q * x ^ 30 := by positivity
  let R := 10 * M / (1 / x ^ 6)
  have pR : 0 < R := by unfold R; positivity
  let s : ℝ := (⌊-R - 10⌋ : ℤ)
  let r := q * x ^ 30 + 10 + R
  have start : s ≤ -R - 10 := Int.floor_le _
  have entry : gridPhase s = 1 := gridPhase_intCast _
  have stop : q * x ^ 30 + 10 ≤ r := le_add_of_nonneg_right pR.le
  have a := data δ lo
  obtain ⟨_,_,flow⟩ := packing_flow
  have one (d : TransportDirection) :
      ∃ f : Family P d s r δ (x ^ 2) M (1 / x ^ 6) α (1 / x ^ 3) (x ^ 2)
        N k K J A ρ ξ D h γ (Z * q * x ^ 23),
        ∃ X : Set Point, MeasurableSet X ∧ volume X ≤
          ENNReal.ofReal (B * P.waste / (3 * x ^ 2 * (1 / x ^ 6) ^ 3)) ∧
          Anchored f (eligible P d M (1 / x ^ 6) α δ k X)
            (reading P.pinwheelCompletion δ d) ∧
          ∀ z, eligible P d M (1 / x ^ 6) α δ k X z →
            TraceFit P d δ (3 * x ^ 2) α (1 / x ^ 6) z := by
    obtain ⟨F⟩ := (flow _ (P.pinwheelCompletion_disjoint hl hl) hp hs d).2.2 s
    obtain ⟨I,Q,g,cover⟩ := grid q pq enough P low d (r := r) F (by linarith) entry
      (by linarith) (by linarith)
    obtain ⟨X,mx,bx,f,_,chosen⟩ := make d P hl hp hs (by positivity) pn (by positivity)
      nk pg sg nf dp price scale ph cap a.relative a.width a.slow a.small a.cost a.speed accuracy
      a.short a.fit a.cap a.tilt (show s ≤ -R by linarith)
      (show q * x ^ 30 + R ≤ r by unfold r; linarith) g cover
    exact ⟨f,X,mx,bx,chosen⟩
  choose f ok using one
  exact ⟨s,r,by linarith,stop,fun j => f (Joint.axis j),fun j => ok (Joint.axis j)⟩

theorem common_scale (pc : 0 < C) (pg : 0 < γ) (sg : γ ≤ 1 / 10) (nf : 0 ≤ ξ)
    (pn : 0 < N) (nk : 0 ≤ k) (dp : launchPrice K J A ρ γ ≤ D)
    (price : ShortPrice K J A ρ D (3 * (k + 1)) N) (scale : 3 * k ≤ D)
    (ph : 0 < h) (pd : 0 < δ₀) (pm : 10 ≤ M) (pa : 0 < α) (sa : α ≤ 1 / 4)
    (accuracy : 36 * (1 + 12 * Real.pi) * α ≤ h) :
    ∃ B Z : ℝ, 0 < B ∧ 0 < Z ∧ ∀ᶠ x : ℝ in atTop,
      ∀ δ : ℝ, 1 / x ^ 2 ≤ δ → δ ≤ 1 / x → 0 < δ ∧ δ ≤ δ₀ ∧ δ ≤ slopeCutoffAngle ∧
      ∀ {n : ℕ} (P : Packing (Fin n) (x ^ 30) (x ^ 30)), P.waste ≤ C * x ^ 18 →
        ∃ s r : ℝ, s ≤ -10 ∧ x ^ 30 + 10 ≤ r ∧
          ∃ f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z, Anchors f B := by
  obtain ⟨B,Z,pb,pz,get⟩ := common_scale_on pc pg sg nf pn nk dp price scale ph pd pm pa sa accuracy
  refine ⟨B,Z,pb,pz,?_⟩
  filter_upwards [get,eventually_ge_atTop (1 : ℝ)] with x supply hx
  intro δ lo hi
  obtain ⟨hp,bound,cut,all⟩ := supply δ lo hi
  have one := @all 1 one_pos (by rw [one_mul]; exact one_le_pow₀ hx)
  rw [one_mul (x ^ 30),mul_one Z] at one
  simp only [mul_one] at one
  exact ⟨hp,bound,cut,@one⟩

end SquarePacking.WastedSpace.SharpWaste.Spans
