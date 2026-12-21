module

public import SquarePacking.HypercubePacking.Basic
public import SquarePacking.Piercing.SideThree.Incidences
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Building test cubes in centred coordinates

A model records a rigid change of variables. Only the geometric bounds on
the three coordinates are needed when proving incidence estimates.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open SquarePacking.HypercubePacking

namespace SquarePacking.Piercing.SideThree.Orbits.Motion

abbrev Test := ℝ → ℝ → ℝ → Prop

def Box (r x y z : ℝ) : Prop := |x| ≤ r ∧ |y| ≤ r ∧ |z| ≤ r

def Inside (P : Test) : Prop := ∀ ⦃x y z⦄, P x y z → Box (3 / 2) x y z

abbrev V := Euclidean 3

def vec (x y z : ℝ) : V := WithLp.toLp 2 ![x, y, z]

/-- A closed unit cube specified by an affine orthogonal coordinate map. -/
def Model (P : Test) : Prop :=
  ∃ (R : V ≃ₗᵢ[ℝ] V) (u : V), ∀ x y z, P x y z ↔
    ∀ i, |(R (vec x y z) + u) i| ≤ 1 / 2

theorem Model.realize {P : Test} (h : Model P) :
    ∃ q : UnitCube 3, ∀ p : Point 3, p ∈ q.closedTile ↔
      P (p 0 - 3 / 2) (p 1 - 3 / 2) (p 2 - 3 / 2) := by
  obtain ⟨R, u, he⟩ := h
  refine ⟨⟨fun i => 3 / 2 - R.symm u i, R.symm⟩, fun p => ?_⟩
  rw [UnitCube.mem_closedTile, he]
  have hv : WithLp.toLp 2 (p - fun i => 3 / 2 - R.symm u i) =
      vec (p 0 - 3 / 2) (p 1 - 3 / 2) (p 2 - 3 / 2) + R.symm u := by
    ext i
    fin_cases i <;> simp [vec] <;> ring
  change (∀ i, |R (WithLp.toLp 2 (p - fun i => 3 / 2 - R.symm u i)) i| ≤ 1 / 2) ↔ _
  rw [hv, map_add, R.apply_symm_apply]

theorem model_box : Model (Box (1 / 2)) := by
  refine ⟨.refl ℝ V, 0, fun x y z => ?_⟩
  simp [Box, vec, Fin.forall_fin_succ]

def row (a : Point 3) (x y z : ℝ) := a 0 * x + a 1 * y + a 2 * z

/-- Precompose with an isometry and an arbitrary translation. -/
theorem Model.change {P : Test} (h : Model P) (a b c : Point 3) (u v w : ℝ)
    (orth : ∀ x y z, row a x y z ^ 2 + row b x y z ^ 2 + row c x y z ^ 2 =
      x ^ 2 + y ^ 2 + z ^ 2) :
    Model fun x y z => P (row a x y z + u) (row b x y z + v) (row c x y z + w) := by
  let T : V →ₗᵢ[ℝ] V :=
    { toFun := fun p =>
        vec (row a (p 0) (p 1) (p 2)) (row b (p 0) (p 1) (p 2)) (row c (p 0) (p 1) (p 2))
      map_add' p q := by
        ext i
        fin_cases i <;> simp [row, vec] <;> ring
      map_smul' r p := by
        ext i
        fin_cases i <;> simp [row, vec] <;> ring
      norm_map' p := by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        exact orth (p 0) (p 1) (p 2) }
  obtain ⟨R, m, hm⟩ := h
  refine ⟨(T.toLinearIsometryEquiv rfl).trans R, R (vec u v w) + m, fun x y z => ?_⟩
  dsimp only
  rw [hm]
  have e : vec (row a x y z + u) (row b x y z + v) (row c x y z + w) =
      T (vec x y z) + vec u v w := by
    ext i
    fin_cases i <;> rfl
  rw [e, map_add, add_assoc]
  rfl

theorem Model.shift {P : Test} (h : Model P) (u v w : ℝ) :
    Model fun x y z => P (x - u) (y - v) (z - w) := by
  simpa [row, sub_eq_add_neg] using
    h.change ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] (-u) (-v) (-w) (by simp [row])

theorem Model.xz {P : Test} (h : Model P) {c s : ℝ} (unit : c ^ 2 + s ^ 2 = 1) :
    Model fun x y z => P (c * x - s * z) y (s * x + c * z) := by
  simpa [row, sub_eq_add_neg] using
    h.change ![c, 0, -s] ![0, 1, 0] ![s, 0, c] 0 0 0 (by
      intro x y z
      simp [row]
      linear_combination (x ^ 2 + z ^ 2) * unit)

theorem Model.yz {P : Test} (h : Model P) {c s : ℝ} (unit : c ^ 2 + s ^ 2 = 1) :
    Model fun x y z => P x (c * y + s * z) (-s * y + c * z) := by
  simpa [row] using
    h.change ![1, 0, 0] ![0, c, s] ![0, -s, c] 0 0 0 (by
      intro x y z
      simp [row]
      linear_combination (y ^ 2 + z ^ 2) * unit)

theorem near {f g : ℝ → ℝ} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (h : f 0 < g 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < g t :=
  (hf.eventually_lt hg h).filter_mono nhdsWithin_le_nhds

/-- Any fixed point that occurs arbitrarily late lies in the limiting slab. -/
theorem limit_slab {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), |f t| ≤ 1 / 2 → |f 0| ≤ 1 / 2 := by
  by_cases h : |f 0| ≤ 1 / 2
  · exact .of_forall fun _ _ => h
  filter_upwards [near continuousAt_const hf.abs (lt_of_not_ge h)] with t ht
  exact fun h' => (ht.not_ge h').elim

/-- An infinitesimal perturbation. `Q` bounds the eventual hits at each fixed point. -/
structure Perturbs (P : ℝ → Test) (Q : Test) : Prop where
  model : ∀ t, Model (P t)
  inside : ∀ᶠ t in 𝓝[>] (0 : ℝ), Inside (P t)
  limit : ∀ x y z, ∀ᶠ t in 𝓝[>] (0 : ℝ), P t x y z → Q x y z

end SquarePacking.Piercing.SideThree.Orbits.Motion
