module

public import SquarePacking.SquareCovering.Sharp.Approximations
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One finite grid covers the retained labels and all physical sections -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s a b l r C W u y σ : ℝ}
    {d : TransportDirection} {F : TransverseFlow (d.sectionVelocity (speed t L δ)) s}
    {x A : ℝ} {I : Finset ℤ} {Q : ↥I → WindowProfile}

def gridLoss (x E : ℝ) := longLoss x E + 3 * transportFactor * E

def GridCover (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s)
    (r W Z : ℝ) (I : Finset ℤ) :=
  ∀ u ∈ Icc s r, ∃ Y : Set ℝ, MeasurableSet Y ∧ volume Y ≤ ENNReal.ofReal Z ∧
    ∀ z ∈ Icc 0 L, z ∉ Y → ∃ i : ↥I, F.label (z, u) ∈ Icc (edge W i) (edge W (i.val + 1))

theorem retained_grid :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {t : Fin n → UnitSquare} {L x δ : ℝ},
      Covers t (rect L L) → 0 ≤ L → n = number ⊤ L →
      5 ≤ x → 0 < δ → δ ≤ 1 / 4 → 1 / x ^ 17 ≤ δ / 4 →
      ∀ d : TransportDirection, ∀ᵐ s : ℝ, s ≤ -(x ^ 25 + 11) → ∀ r ≥ L + (x ^ 25 + 11),
      ∀ F : TransverseFlow (d.sectionVelocity (speed t L δ)) s,
      ∃ I : Finset ℤ, RetainedGrid F r x C I ∧
        GridCover F r (x ^ 8) (gridLoss x (n - L ^ 2 : ℝ)) I := by
  classical
  obtain ⟨C, pc, get⟩ := long_selection
  refine ⟨C, pc, ?_⟩
  intro n t L x δ c hl opt hx hp hd small d
  filter_upwards [get c hl opt hx hp hd small d] with s pick
  intro start r stop F
  obtain ⟨_, _, ctrl⟩ := mass_control
  have hs : δ ≤ Real.pi / 8 := by linarith [Real.pi_gt_three]
  have cv := (flow c hl (ctrl hl c) hp hs d).1
  obtain ⟨J, cover⟩ := finite_grid F cv (by positivity : 0 < x ^ 8) L r
  obtain ⟨_, _, _, keep, good⟩ := pick start r stop F
  let W := x ^ 8
  let I := J.filter fun i => LongWindow t L δ x C d F r (edge W i) (edge W (i + 1))
  refine ⟨I, fun _ hi => (Finset.mem_filter.mp hi).2, ?_⟩
  intro u hu
  obtain ⟨Y, m, vol, out⟩ := good u hu
  refine ⟨Y, m, vol, ?_⟩
  intro z hz hy
  have ok := out z hz hy
  have ez : F.position u (F.label (z, u)) = z := F.position_label (z, u)
  obtain ⟨i, hi, hit⟩ := cover u hu (F.label (z, u)) (by rw [ez]; exact hz)
  exact ⟨⟨i, Finset.mem_filter.mpr ⟨hi, keep _ ok.1 ok.2 _ _ hit (cell_width ..)⟩⟩, hit⟩

theorem GridCover.enter {Z : ℝ} (grid : GridCover F r W Z I) (sr : s ≤ r) :
    ∃ Y : Set ℝ, volume Y ≤ ENNReal.ofReal Z ∧
      ∀ y ∈ Icc 0 L, y ∉ Y → ∃ i : ↥I, y ∈ Icc (edge W i) (edge W (i.val + 1)) := by
  obtain ⟨Y, _, size, cover⟩ := grid s (left_mem_Icc.mpr sr)
  refine ⟨Y, size, fun y hy out => ?_⟩
  have eq : F.label (y, s) = y := (F.bijective s).injective
    ((F.position_label (y, s)).trans (F.initial y).symm)
  simpa only [eq] using cover y hy out

end SquarePacking.SquareCovering.Sharp
