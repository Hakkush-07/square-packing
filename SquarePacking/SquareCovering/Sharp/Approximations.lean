module

public import SquarePacking.SquareCovering.Sharp.LongProfile
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both label-integrated approximation estimates on one retained grid -/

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

def RetainedGrid (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s)
    (r x C : ℝ) (I : Finset ℤ) :=
  ∀ i ∈ I, LongWindow t L δ x C d F r (edge (x ^ 8) i) (edge (x ^ 8) (i + 1))

def OnGrid (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s)
    (r W : ℝ) (Q : ↥I → WindowProfile) :=
  ∀ i, (Q i).Fits F (edge W i) (edge W (i + 1)) s r ∧ W ≤ 2 * (Q i).M

def gridError (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s)
    (W : ℝ) (Q : ↥I → WindowProfile) (f : ℝ → ℝ → ℝ) :=
  ∑ i : ↥I, ∫⁻ y in labels W i, pathCost (Q i) F (edge W i) (fun u => f u y)

theorem grid_mass (c : Covers t (rect L L)) (hl : 0 ≤ L) (sr : s ≤ r) (pw : 0 < W)
    (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s) (I : Finset ℤ) :
    (∑ i : ↥I, swept F (density t L 200 ∘ d.physical) (edge W i) (edge W (i + 1)) s r) ≤
      (diskArea 200).toReal * (n - L ^ 2 : ℝ) := by
  apply sum_regions c hl (fun _ => sr)
  intro i j y _ a _ b _
  exact Subtype.ext (by_contra fun ne => disjoint_left.mp (labels_disjoint pw ne) a b)

/-- Formula (5.2). No dependence on the cardinality of the retained grid.
The same interpolated means work in both estimates. -/
theorem two_approximations :
    ∃ B V A : ℝ, 0 < B ∧ 0 < V ∧ 0 < A ∧
    ∀ {n : ℕ} {t : Fin n → UnitSquare} {L δ : ℝ},
      Covers t (rect L L) → 0 ≤ L → n = number ⊤ L → 0 < δ → δ ≤ 1 / 4 →
    ∀ {s r x C : ℝ} {d : TransportDirection}
      {F : TransverseFlow (d.sectionVelocity (speed t L δ)) s}
      {I : Finset ℤ} {Q : ↥I → WindowProfile},
      5 ≤ x → s ≤ -1 → s + 2 ≤ r → A * (1 / x ^ 11) < δ →
      RetainedGrid F r x C I → OnGrid F r (x ^ 8) Q →
      let E := (n : ℝ) - L ^ 2
      let cost := (2 * x ^ 8 + 2) * B * ((diskArea 200).toReal * E)
      gridError F (x ^ 8) Q F.position ≤ ENNReal.ofReal cost ∧
      gridError F (x ^ 8) Q (fun _ y => y) ≤ ENNReal.ofReal cost + ENNReal.ofReal (V * E ^ 2) := by
  obtain ⟨B, pb, grad⟩ := component_gradient
  obtain ⟨V, pv, travel⟩ := straighten
  obtain ⟨A, pa, real⟩ := real_long
  refine ⟨B, V, A, pb, pv, pa, ?_⟩
  intro n t L δ c hl opt hp hd s r x C d F I Q hx start time low grid data E cost
  have hs : δ ≤ Real.pi / 8 := by linarith [Real.pi_gt_three]
  obtain ⟨_, _, ctrl⟩ := mass_control
  have cv := (flow c hl (ctrl hl c) hp hs d).1.continuous
  have px : 0 < x := by linarith
  have sr : s ≤ r := by linarith
  have pw : 0 < x ^ 8 := by positivity
  obtain ⟨a, ma, area, away⟩ := travel c hl opt hp hd F start sr
  have total := grid_mass c hl sr pw F I
  refine label_sum (C := (2 * x ^ 8 + 2) * B) pw (by positivity)
    (fun _ => swept_nonneg F (fun _ => ENNReal.toReal_nonneg) _ _ sr) total ma area ?_ ?_
  · intro i y hy
    exact moving_profile_cost (data i).1 hp hs cv pb.le (grad c hl hp hs d) pw (data i).2
      (real c hl hp hs hx start time low (grid i i.property)) (Ioo_subset_Icc_self hy)
  intro i y _
  let g := tiltNorm t L δ d
  let f := fun v => ENNReal.ofReal |g (F.position v y, v) - g (y, v)|
  have cg := tilt_cont t L hp hs d
  have mf : Measurable f := ((cg.comp ((F.continuous_trajectory y).prodMk continuous_id')).sub
    (cg.comp (continuous_const.prodMk continuous_id'))).abs.measurable.ennreal_ofReal
  have travel' : (∫⁻ v in Icc (Q i).work.first (Q i).work.last, f v) ≤ a y :=
    (lintegral_mono_set (data i).1.sub).trans (away y)
  apply le_trans _ (add_le_add le_rfl travel')
  unfold pathCost
  rw [← lintegral_add_right _ mf]
  apply lintegral_mono
  intro v
  have h := abs_sub_le (g (y, v)) (g (F.position v y, v)) ((Q i).uncut F (edge (x ^ 8) i) 0 v)
  rw [abs_sub_comm (g (y, v)) (g (F.position v y, v)), add_comm] at h
  exact (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_add_le ..)

end SquarePacking.SquareCovering.Sharp
