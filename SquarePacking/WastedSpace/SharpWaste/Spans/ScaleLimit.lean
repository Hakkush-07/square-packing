module

public import SquarePacking.WastedSpace.SharpWaste.Spans.EnergyLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform room for the finite span estimates
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Spans

open Filter Topology

def fullEnergy (s B T η size Z k C U V M y A P N : ℝ) :=
  scaledEnergy y s B size V M A P (scaledJump y s B T η size Z k C U M N)

theorem energy_at_zero (s B T η size Z k C U V M A P N : ℝ) :
    fullEnergy s B T η size Z k C U V M 0 A P N = limitingEnergy s B M A P N := by
  simp [fullEnergy,scaledEnergy,separateEnergy,separateLimit,
    scaledJump,scaledEndpoint,scaledRate,scaledArea,
    profilePrice,limitingEnergy]

theorem scale_limit {ε s B M η : ℝ} (pe : 0 < ε) (ps : 0 < s)
    (small : Within ε M (limitingEnergy s B M) (tolerance ε / 4))
    (T size Z k C U V : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      Within ε M (fullEnergy s B T η size Z k C U V M (1 / x)) (tolerance ε / 4) := by
  have lim : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero
  suffices h : ∀ᶠ y in 𝓝 (0 : ℝ),
      Within ε M (fullEnergy s B T η size Z k C U V M y) (tolerance ε / 4) from lim.eventually h
  apply uniform_within (F := fullEnergy s B T η size Z k C U V M) pe
  · intro A pa P N
    have d := (distance_pos pa).ne'
    unfold fullEnergy scaledEnergy separateEnergy profilePrice scaledJump scaledEndpoint
      scaledArea scaledRate
    unfold distance at d ⊢
    fun_prop (disch := first | assumption | positivity)
  intro A ha P hp N hn
  rw [energy_at_zero]
  exact small A ha P hp N hn

end SquarePacking.WastedSpace.SharpWaste.Spans
