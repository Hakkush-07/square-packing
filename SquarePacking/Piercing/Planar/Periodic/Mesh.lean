module

public import SquarePacking.Piercing.Planar.Periodic.Disks
public import SquarePacking.Piercing.Planar.Periodic.Rotation
public import SquarePacking.Piercing.Planar.Periodic.Sweep
public import SquarePacking.Piercing.Planar.Triangle

/-! # Finite geometric data for the periodic argument

Index the faces and side incidences in a period. The mesh packages
the facts used in the score calculation. Assembly constructs it from
the periodic Delaunay faces and transfers their induced graph bound.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.Planar

open HypercubePacking MeasureTheory

open Real

def area (v : Fin 3 → Point 2) :=
  |(v 1 0 - v 0 0) * (v 2 1 - v 0 1) - (v 1 1 - v 0 1) * (v 2 0 - v 0 0)| / 2

theorem heron_area (v : Fin 3 → Point 2) :
    Heron (sideLength v 0) (sideLength v 1) (sideLength v 2) (area v) := by
  rw [Heron, area, div_pow, sq_abs, sideLength_sq, sideLength_sq, sideLength_sq]
  rw [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl]
  ring

def circumHeight (v : Fin 3 → Point 2) : Fin 3 → ℝ :=
  let a := sideLength v 0
  let b := sideLength v 1
  let c := sideLength v 2
  ![sideHeight a b c (area v), sideHeight b a c (area v), sideHeight c a b (area v)]

def midpoint (v : Fin 3 → Point 2) (i : Fin 3) : Point 2 :=
  fun j => (v i j + v (i + 1) j) / 2

/-- Data supplied by a periodic Delaunay triangulation. The estimates
need only an injection into the motif, sorted face lengths, an upper bound on total area
and matching incidences with two empty disks in a common edge frame.
The incidence permutation need not encode the full adjacency relation. -/
structure Mesh (P : PeriodicCover 2) where
  n : ℕ
  site : Fin n ↪ ↥P.marks
  v : Fin (2 * n) → Fin 3 → Point 2
  vertices : ∀ i j, v i j ∈ marked P
  ordered : ∀ i, sideLength (v i) 0 ≤ sideLength (v i) 1 ∧
    sideLength (v i) 1 ≤ sideLength (v i) 2
  positive : ∀ i, 0 < area (v i)
  area_le : ∑ i, area (v i) ≤ (volume P.cell).toReal
  opp : Equiv.Perm (Fin (2 * n) × Fin 3)
  same : ∀ e, sideLength (v (opp e).1) (opp e).2 = sideLength (v e.1) e.2
  disks : ∀ e : Fin (2 * n) × Fin 3, ∃ R : Frame,
    let S := localMarks P R (midpoint (v e.1) e.2)
    let t := sideLength (v e.1) e.2
    EmptyCircumdisk S t (circumHeight (v e.1) e.2) ∧
    EmptyCircumdisk S t (-circumHeight (v (opp e).1) (opp e).2)

namespace Mesh

variable {P : PeriodicCover 2} (M : Mesh P)

/-- Pointwise Euler bound on the graph induced by the marks of any test
square. Count every edge twice, once for each incident triangle. -/
def InducedEuler : Prop :=
  ∀ θ, EulerAt P (fun k => vertexRegion (rotation θ) (M.site k).val)
    (fun i => edgeRegion (rotation θ) (M.v i)) (fun i => faceRegion (rotation θ) (M.v i))

def face (i : Fin (2 * M.n)) : Face where
  a := sideLength (M.v i) 0
  b := sideLength (M.v i) 1
  c := sideLength (M.v i) 2
  A := area (M.v i)
  angle := direction (M.v i)
  nonneg := sideLength_nonneg _ _
  ab := (M.ordered i).1
  bc := (M.ordered i).2
  pos := M.positive i
  heron := heron_area _
  radius := by
    obtain ⟨_, h, _⟩ := M.disks (i, 2)
    exact radius_of_empty (sideLength_nonneg _ _) (sideLength_nonneg _ _)
      (sideLength_nonneg _ _) (M.positive i) (heron_area _) h
  closed := by
    intro θ
    simpa [Fin.sum_univ_three] using side_closed (M.v i) θ

theorem face_side (i : Fin (2 * M.n)) (j : Fin 3) :
    (M.face i).side j = sideLength (M.v i) j := by fin_cases j <;> rfl

theorem correction_sum : ∑ i, (M.face i).correction ≤ 0 := by
  have h := sum_charge_nonpos M.opp (fun e => sideLength (M.v e.1) e.2)
    (fun e => circumHeight (M.v e.1) e.2) M.same (by
      intro e
      obtain ⟨R, hp, hq⟩ := M.disks e
      exact ⟨_, localMarks_hit P R (midpoint (M.v e.1) e.2), hp, hq⟩)
  rw [Fintype.sum_prod_type] at h
  simp only [Fin.sum_univ_three] at h
  exact h

theorem overlap_sum (he : M.InducedEuler) :
    ∑ i, (M.face i).S ≤ 2 * ((M.n : ℝ) - (volume P.cell).toReal) := by
  apply sweep (fun k => (M.site k).val) M.v M.face rotation _ _ he
  · intro θ i j
    rw [Face.u, M.face_side]
    exact side_u (M.v i) θ j
  · intro θ i j
    rw [Face.v, M.face_side]
    exact side_v (M.v i) θ j

theorem score_sum (he : M.InducedEuler) :
    ∑ i, (M.face i).score ≤ 2 * (M.n : ℝ) - (volume P.cell).toReal := by
  have ha : ∑ i, (M.face i).A ≤ (volume P.cell).toReal := M.area_le
  simp only [Face.score, Finset.sum_add_distrib]
  linarith only [ha, M.overlap_sum he, M.correction_sum]

theorem score_floor : 2 * (M.n : ℝ) * (1 - √3 / 4) ≤ ∑ i, (M.face i).score := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (M.face i).sharp.1)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_ofNat] at h
  exact h

theorem cost_lower (he : M.InducedEuler) : 2 / √3 ≤ P.cost := by
  have n : (M.n : ℝ) ≤ P.marks.card := by
    exact_mod_cast (show M.n ≤ P.marks.card by simpa using Fintype.card_le_of_embedding M.site)
  rw [PeriodicCover.cost, div_le_div_iff₀ (by positivity)
    (ENNReal.toReal_pos P.positive.ne' P.finite.ne)]
  linarith only [M.score_floor, M.score_sum he, mul_le_mul_of_nonneg_right n (sqrt_nonneg 3)]

theorem unit_sides (he : M.InducedEuler) (eq : P.cost = 2 / √3) (i : Fin (2 * M.n)) :
    (M.face i).a = 1 ∧ (M.face i).b = 1 ∧ (M.face i).c = 1 := by
  apply (M.face i).sharp.2.mp
  apply le_antisymm _ (M.face i).sharp.1
  by_contra! h
  have strict := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => (M.face j).sharp.1)
    ⟨i, Finset.mem_univ _, h⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_ofNat] at strict
  have n : (M.n : ℝ) ≤ P.marks.card := by
    exact_mod_cast (show M.n ≤ P.marks.card by simpa using Fintype.card_le_of_embedding M.site)
  rw [PeriodicCover.cost, div_eq_div_iff (ENNReal.toReal_pos P.positive.ne' P.finite.ne).ne'
    (by positivity)] at eq
  linarith only [strict, M.score_sum he, eq, mul_le_mul_of_nonneg_right n (sqrt_nonneg 3)]

end Mesh

end SquarePacking.Piercing.Planar
