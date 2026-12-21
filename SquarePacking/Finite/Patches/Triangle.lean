module

public import SquarePacking.Finite.Patches.Measure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One triangle test for the finite and periodic certificates

Brunn–Minkowski is a named classical input. The trial vector can be
chosen by any method. Only three linear inequalities need to be checked
after fixing it, even if the Gram matrix is singular.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace SquarePacking.Finite

namespace Patches
open Real

def Barycentric (w : Fin 3 → ℝ) := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

/-- Three-set planar Brunn–Minkowski, in the inclusion form. -/
def BrunnMinkowski : Prop :=
  ∀ (w : Fin 3 → ℝ), Barycentric w → ∀ (A : Fin 3 → Set Point) (B : Set Point),
    (∀ i, IsCompact (A i) ∧ (A i).Nonempty) → IsCompact B →
    (∀ p : Fin 3 → Point, (∀ i, p i ∈ A i) → (∑ i, w i • p i) ∈ B) →
    ∑ i, w i * √(volume.real (A i)) ≤ √(volume.real B)

def dot (w v : Fin 3 → ℝ) := ∑ i, w i * v i

/-- A source rectangle is either inherited in full, ignored, or clipped at
all three vertices. The hulls may be smaller than the actual intersections. -/
def Vertex (r : Patch) (q : UnitSquare) (w : Fin 3 → ℝ) (full : ℝ) (v : Fin 3 → ℝ) : Prop :=
  (v = 0 ∧ (full = 0 ∨ (r.region ⊆ q.closedTile ∧ full ≤ r.cost))) ∨
  (full = 0 ∧ ∃ A : Fin 3 → Set Point,
    (∀ i, IsCompact (A i) ∧ (A i).Nonempty ∧ 0 ≤ v i ∧
      v i ^ 2 ≤ r.density * volume.real (A i)) ∧
    ∀ p : Fin 3 → Point, (∀ i, p i ∈ A i) →
      (∑ i, w i • p i) ∈ q.closedTile ∩ r.region)

theorem Vertex.lower (bm : BrunnMinkowski) {r : Patch} {q : UnitSquare} {full : ℝ}
    {w v : Fin 3 → ℝ} (hw : Barycentric w) (H : Vertex r q w full v) :
    full + dot w v ^ 2 ≤ r.mass q.closedTile := by
  rcases H with ⟨rfl,h⟩ | ⟨rfl,A,h,hsub⟩
  · rcases h with rfl | ⟨hs,le⟩
    · simpa [dot, Patch.mass] using (show 0 ≤ (r.density : ℝ) *
        volume.real (q.closedTile ∩ r.region) from
          mul_nonneg r.density.coe_nonneg measureReal_nonneg)
    · simpa [dot, r.full hs] using le
  have comp : IsCompact (q.closedTile ∩ r.region) :=
    (isCompact_Icc.prod isCompact_Icc).inter_left q.isClosed_closedTile
  have le : dot w v ≤ √(r.mass q.closedTile) := calc
    _ ≤ ∑ i, w i * (√(r.density : ℝ) * √(volume.real (A i))) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw.1 i)
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le (h i).2.2.2
    _ = √(r.density : ℝ) * ∑ i, w i * √(volume.real (A i)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      rw [Patch.mass, Real.sqrt_mul (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (bm w hw A _ (fun i => ⟨(h i).1,(h i).2.1⟩) comp hsub) (by positivity)
  rw [zero_add]
  have h₀ : 0 ≤ dot w v := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw.1 i) (h i).2.2.1
  exact (sq_le_sq₀ h₀ (Real.sqrt_nonneg _)).mpr le |>.trans_eq
    (Real.sq_sqrt (mul_nonneg (by positivity) measureReal_nonneg))

variable {ι : Type} [Fintype ι] (R : ι → Patch)

def Triangle (q : UnitSquare) : Prop :=
  ∃ w z : Fin 3 → ℝ, Barycentric w ∧ ∃ (full : ι → ℝ) (v : ι → Fin 3 → ℝ),
    (∀ i, Vertex (R i) q w (full i) (v i)) ∧
    ∀ j, 1 ≤ ∑ i, (full i + 2 * v i j * dot z (v i) - dot z (v i) ^ 2)

theorem triangle_mass (bm : BrunnMinkowski) {q : UnitSquare} (t : Triangle R q) :
    1 ≤ (board R).mass q := by
  obtain ⟨w,z,hw,full,v,hv,he⟩ := t
  rw [Density.mass, mass]
  calc
    _ = ∑ j, w j * 1 := by simp [hw.2]
    _ ≤ ∑ j, w j * ∑ i, (full i + 2 * v i j * dot z (v i) - dot z (v i)^2) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (he j) (hw.1 j)
    _ ≤ _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro i _
      apply le_trans _ ((hv i).lower bm hw)
      let d := dot z (v i)
      have e (j) : w j * (full i + 2*v i j*d-d^2) =
          w j*(full i-d^2) + w j*v i j*(2*d) := by ring
      change (∑ j, w j * (full i + 2*v i j*d-d^2)) ≤ _
      simp_rw [e, Finset.sum_add_distrib, ← Finset.sum_mul, hw.2]
      change _ + dot w (v i)*(2*d) ≤ _
      linarith [sq_nonneg (dot w (v i) - d)]

end Patches

end SquarePacking.Finite
