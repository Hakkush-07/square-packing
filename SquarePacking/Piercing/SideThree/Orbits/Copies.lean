module

public import SquarePacking.Piercing.SideThree.Orbits.Model
import Mathlib.Tactic.Ring

/-! # Counting copies with multiplicity

First reflect a test across the three coordinate planes. Then sum those
eight tests over all six orders of the axes, including ties.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open SquarePacking.HypercubePacking

namespace SquarePacking.Piercing.SideThree.Orbits.Motion

open Prism

abbrev Count := ℝ → ℝ → ℝ → ℕ

/-- There is a family of n moving unit cubes with this pointwise hit bound. -/
def Attains (n : ℕ) (B : Count) : Prop :=
  ∃ T : ℝ → Fin n → Test, (∀ t i, Model (T t i)) ∧
    (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, Inside (T t i)) ∧
    ∀ x y z, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∑ i, hit (T t i x y z) ≤ B x y z

theorem hit_mono {P Q : Prop} (h : P → Q) : hit P ≤ hit Q := by
  simp only [hit]
  grind

theorem Perturbs.repeat {P : ℝ → Test} {Q : Test} (spec : Perturbs P Q) (n : ℕ) :
    Attains n fun x y z => n * hit (Q x y z) := by
  refine ⟨fun t _ => P t, fun t _ => spec.model t, spec.inside.mono fun _ h _ => h, ?_⟩
  intro x y z
  filter_upwards [spec.limit x y z] with t h
  simpa using Nat.mul_le_mul_left n (hit_mono h)

theorem Perturbs.single {P : ℝ → Test} {Q : Test} (spec : Perturbs P Q) :
    Attains 1 fun x y z => hit (Q x y z) := by
  simpa only [one_mul] using spec.repeat 1

theorem fixed {P : Test} (model : Model P) (inside : Inside P) :
    Attains 1 fun x y z => hit (P x y z) :=
  (show Perturbs (fun _ => P) P from
    ⟨fun _ => model, .of_forall fun _ => inside, fun _ _ _ => .of_forall fun _ => id⟩).single

namespace Attains

variable {n m : ℕ} {A B : Count}

theorem mono (a : Attains n A) (le : ∀ x y z, A x y z ≤ B x y z) : Attains n B := by
  obtain ⟨T, model, inside, bound⟩ := a
  exact ⟨T, model, inside, fun x y z => (bound x y z).mono fun _ h => h.trans (le x y z)⟩

theorem add (a : Attains n A) (b : Attains m B) :
    Attains (n + m) (fun x y z => A x y z + B x y z) := by
  obtain ⟨T, mt, it, bt⟩ := a
  obtain ⟨U, mu, iu, bu⟩ := b
  refine ⟨fun t => Fin.append (T t) (U t), ?_, ?_, ?_⟩
  · intro t i
    dsimp only
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact mt t j
    · rw [Fin.append_right]; exact mu t j
  · filter_upwards [it, iu] with t h k i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact h j
    · rw [Fin.append_right]; exact k j
  · intro x y z
    filter_upwards [bt x y z, bu x y z] with t h k
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    exact Nat.add_le_add h k

private theorem pre (a : Attains n A) (u v w : ℝ → ℝ → ℝ → ℝ)
    (mod : ∀ P, Model P → Model fun x y z => P (u x y z) (v x y z) (w x y z))
    (box : ∀ x y z, Box (3 / 2) (u x y z) (v x y z) (w x y z) → Box (3 / 2) x y z) :
    Attains n fun x y z => A (u x y z) (v x y z) (w x y z) := by
  obtain ⟨T, mt, it, bt⟩ := a
  exact ⟨fun t i x y z => T t i (u x y z) (v x y z) (w x y z), fun t i => mod _ (mt t i),
    it.mono fun _ h i x y z e => box x y z (h i e), fun _ _ _ => bt _ _ _⟩

theorem flip (a : Attains n A) : Attains n fun x y z => A (-x) y z := by
  apply a.pre (fun x _ _ => -x) (fun _ y _ => y) (fun _ _ z => z)
  · intro P h
    simpa [row] using h.change ![-1, 0, 0] ![0, 1, 0] ![0, 0, 1] 0 0 0 (by simp [row])
  · simp [Box]

theorem xy (a : Attains n A) : Attains n fun x y z => A y x z := by
  apply a.pre (fun _ y _ => y) (fun x _ _ => x) (fun _ _ z => z)
  · intro P h
    simpa [row] using h.change ![0, 1, 0] ![1, 0, 0] ![0, 0, 1] 0 0 0 (by simp [row, add_comm])
  · exact fun _ _ _ h => ⟨h.2.1, h.1, h.2.2⟩

theorem yz (a : Attains n A) : Attains n fun x y z => A x z y := by
  apply a.pre (fun x _ _ => x) (fun _ _ z => z) (fun _ y _ => y)
  · intro P h
    simpa [row] using h.change ![1, 0, 0] ![0, 0, 1] ![0, 1, 0] 0 0 0 (by
      intro x y z
      simp [row]
      ring)
  · exact fun _ _ _ h => ⟨h.1, h.2.2, h.2.1⟩

end Attains

def pair (P : Test) (x y z : ℝ) := hit (P x y z) + hit (P x y (-z))
def four (P : Test) (x y z : ℝ) := pair P x y z + pair P x (-y) z
def oct (P : Test) (x y z : ℝ) := four P x y z + four P (-x) y z

theorem oct_abs (P : Test) (x y z : ℝ) : oct P x y z = oct P |x| |y| |z| := by
  have p (i j : ℝ) : pair P i j |z| = pair P i j z := by
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h]
    simp only [pair, neg_neg, add_comm]
  have f (i : ℝ) : four P i |y| |z| = four P i y z := by
    rcases le_total 0 y with h | h
    · simp only [abs_of_nonneg h, four, p]
    rw [abs_of_nonpos h]
    simp only [four, neg_neg, p, add_comm]
  rcases le_total 0 x with h | h
  · simp only [abs_of_nonneg h, oct, f]
  rw [abs_of_nonpos h]
  simp only [oct, neg_neg, f, add_comm]

def total (A : Count) (x y z : ℝ) :=
  (A x y z + A x z y) + (A y x z + A y z x) + (A z x y + A z y x)

theorem signs {P : Test} (a : Attains 1 (fun x y z => hit (P x y z))) :
    Attains 8 (fun x y z => oct P |x| |y| |z|) := by
  have p : Attains 2 (pair P) := a.add a.yz.xy.flip.xy.yz
  have f : Attains 4 (four P) := p.add p.xy.flip.xy
  exact (f.add f.flip).mono fun x y z => (oct_abs P x y z).le

theorem orbit {P : Test} (a : Attains 1 (fun x y z => hit (P x y z))) :
    Attains 48 (fun x y z => total (oct P) |x| |y| |z|) := by
  have t := signs a
  have u := t.add t.yz
  exact (u.add u.xy).add u.xy.yz

end SquarePacking.Piercing.SideThree.Orbits.Motion
