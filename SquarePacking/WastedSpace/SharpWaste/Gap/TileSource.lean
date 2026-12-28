module

public import SquarePacking.WastedSpace.SharpWaste.Gap.PhaseSource
public import SquarePacking.WastedSpace.SharpWaste.SignedError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The exact phase rate on a tile and its smoothing error -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real FourAngles

variable {n : ℕ} {L x a γ p δ σ : ℝ} {P : Packing (Fin n) L L}

def actualSource (P : Packing (Fin n) L L) (γ δ : ℝ) (z : Point) :=
  sin γ * capVelocity P.pinwheelCompletion δ z - windowSource P.pinwheelCompletion δ .vertical z

/-- The low cutoff keeps both low slopes unchanged. The high tiles
have one signed angle, allowed to have either sign. -/
def PhaseAngles (P : Packing (Fin n) L L) (δ σ γ : ℝ) :=
  0 < σ ∧ σ ≤ |γ| ∧ |γ| ≤ δ / 2 ∧
    ∀ i, (P.tile i).inclination ≤ σ / 2 ∨ (P.tile i).signedAngle = γ

theorem PhaseAngles.small (shape : PhaseAngles P δ σ γ) (i : Fin n) :
    (P.tile i).inclination ≤ δ / 2 := by
  rcases shape.2.2.2 i with low|high
  · linarith [shape.2.1,shape.2.2.1,shape.1]
  rw [← UnitSquare.abs_signedAngle,high]
  exact shape.2.2.1

theorem PhaseAngles.split (shape : PhaseAngles P δ σ γ)
    (hp : 0 < δ) (hs : δ ≤ slopeCutoffAngle) (i : Fin n) :
    let q := P.tile i
    slopePhase γ (slopeWeight δ q) = slopePhase γ (slopeWeight σ q) +
      (1 - cos γ) * highBit |γ| q.inclination := by
  intro q
  have cap : δ ≤ π / 8 := by unfold slopeCutoffAngle at hs; linarith [pi_pos]
  have pd : σ ≤ δ := by linarith [shape.2.1,shape.2.2.1]
  rw [slopeWeight_eq hp cap (shape.small i)]
  rcases shape.2.2.2 i with low|high
  · have ne : q.inclination ≠ |γ| := by unfold q; linarith [shape.1,shape.2.1]
    rw [slopeWeight_eq shape.1 (pd.trans cap) low,highBit,ite_eq_right ne,mul_zero,add_zero]
  have eq : q.inclination = |γ| := by rw [← UnitSquare.abs_signedAngle]; exact congrArg _ high
  have sm : |γ| ≤ 1 / 2 := by
    unfold slopeCutoffAngle at hs
    linarith [shape.2.2.1,pi_le_four]
  have pc : 0 < cos γ := by
    nlinarith [one_sub_sq_div_two_le_cos (x := γ),sq_abs γ,
      pow_le_pow_left₀ (abs_nonneg _) sm 2]
  rw [slopeWeight_zero shape.1 (shape.2.1.trans_eq eq.symm),highBit,ite_eq_left eq]
  change slopePhase γ (tan (P.tile i).signedAngle) = _
  rw [high,slope_high pc]
  simp [slopePhase]

private theorem compare_rate {A B e v w θ u s c : ℝ}
    (full : |v - tan θ| ≤ A * e) (low : |w - u| ≤ A * e)
    (near : |s - θ| ≤ B * e) (small : |s| ≤ 1 / 2) (ang : |θ| ≤ 1 / 2)
    (split : slopePhase γ (tan θ) = slopePhase γ u + c) :
    |sin γ * v - ((cos s)⁻¹ - 1) - slopePhase γ v| +
      |slopePhase γ v - (slopePhase γ w + c)| ≤ (5 * A + B) * e := by
  have pc : 0 < cos θ := by
    nlinarith only [one_sub_sq_div_two_le_cos (x := θ),sq_abs θ,
      pow_le_pow_left₀ (abs_nonneg _) ang 2]
  have err : |(cos s)⁻¹ - (cos θ)⁻¹| ≤ B * e := by
    have h := secant_diff ⟨abs_nonneg _,small⟩ ⟨abs_nonneg _,ang⟩ le_rfl
    rw [cos_abs,cos_abs,show 2 * (1 / 2 : ℝ) = 1 by norm_num,one_mul] at h
    exact h.trans ((abs_abs_sub_abs_le ..).trans near)
  have root := (slope_close _ _).trans full
  rw [slope_secant pc,one_div] at root
  have h₁ := (slope_lipschitz γ _ _).trans (mul_le_mul_of_nonneg_left full zero_le_two)
  have h₂ := (slope_lipschitz γ _ _).trans (mul_le_mul_of_nonneg_left low zero_le_two)
  rw [abs_le] at h₁ h₂ root err
  refine (add_le_add (d := 4 * A * e) (b := (A + B) * e) ?_ ?_).trans_eq (by ring)
  · rw [abs_le,slopePhase]
    constructor <;> linarith only [root,err]
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,split]

-- Compare the two cutoffs and the signed angle on the same completed tile.
theorem source_at_tile :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L δ σ γ : ℝ} (P : Packing (Fin n) L L),
    0 ≤ L → 0 < δ → δ ≤ slopeCutoffAngle → PhaseAngles P δ σ γ → ∀ i z,
    z ∈ (P.tile i).closedTile →
    |actualSource P γ δ z - phaseSource P γ δ z| +
      |phaseSource P γ δ z - (phaseSource P γ σ z +
        (1 - cos γ) * highBit |γ| (P.tile i).inclination)| ≤
        C * wasteAt P.pinwheelCompletion z := by
  obtain ⟨A,pa,vel⟩ := velocity_error
  obtain ⟨B,pb,field⟩ := exists_signedField_error
  refine ⟨5 * A + B,by positivity,?_⟩
  intro n L δ σ γ P hl hp hs shape i z hit
  have hd := P.pinwheelCompletion_disjoint hl hl
  have cap : δ ≤ π / 8 := by unfold slopeCutoffAngle at hs; linarith [pi_pos]
  have half : δ ≤ 1 / 2 := by unfold slopeCutoffAngle at hs; linarith [pi_le_four]
  have sub : σ ≤ δ := by linarith [shape.2.1,shape.2.2.1]
  let Q := P.pinwheelCompletion
  let q := P.tile i
  let e := wasteAt Q z
  have hit' : z ∈ (Q (.inl i)).closedTile := hit
  have full : |capVelocity Q δ z - slopeWeight δ q| ≤ A * e := vel Q hd hp cap (.inl i) z hit'
  have low : |capVelocity Q σ z - slopeWeight σ q| ≤ A * e :=
    vel Q hd shape.1 (sub.trans cap) (.inl i) z hit'
  have near : |signedField Q δ z - q.signedAngle| ≤ B * e :=
    field Q hd hp cap (.inl i) z hit' (shape.small i)
  have ang : |q.signedAngle| ≤ 1 / 2 :=
    (q.abs_signedAngle.trans_le (shape.small i)).trans (by linarith only [hp,half])
  have large : |capVelocity Q δ z - tan q.signedAngle| ≤ A * e := by
    rw [← slopeWeight_eq hp cap (show q.inclination ≤ δ / 2 from shape.small i)]
    exact full
  have eq := shape.split hp hs i
  dsimp only at eq
  rw [slopeWeight_eq hp cap (shape.small i)] at eq
  exact compare_rate large low near ((signed_bound hd hp z).trans half) ang eq

end SquarePacking.WastedSpace.SharpWaste.Gap
