module

public import SquarePacking.Piercing.SideThree.Twenty.Data
public import SquarePacking.Piercing.SideThree.Twenty.Escape

/-! # Coordinate-parallel edges and signed slab tests -/

@[expose] public section
noncomputable section
namespace SquarePacking.Piercing.SideThree.Twenty

open HypercubePacking

/-- A permutation of the axes followed by reflections about the container centre. -/
def normalizePoint (σ : Equiv.Perm (Fin 3)) (flip : Fin 3 → Bool) (p : Point 3) : Point 3 :=
  fun i => if flip i then 3 - p (σ.symm i) else p (σ.symm i)


def AxialCover (S : Finset (Point 3)) : Prop :=
  ∀ q : UnitCube 3, ParallelEdge q → q.closedTile ⊆ container 3 3 → ∃ p ∈ S, p ∈ q.closedTile

theorem AxialCover.view {S : Finset (Point 3)} (h : AxialCover S)
    (σ : Equiv.Perm (Fin 3)) (flip : Fin 3 → Bool) :
    AxialCover (S.image (normalizePoint σ flip)) := by
  intro q hpq hq
  let sign (i : Fin 3) : ℝ ≃ₗᵢ[ℝ] ℝ := if flip i then .neg ℝ else .refl ℝ ℝ
  let R := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).trans
    (LinearIsometryEquiv.piLpCongrRight 2 sign)
  let c : Point 3 := fun j => if flip (σ j) then 3 - q.center (σ j) else q.center (σ j)
  let r : UnitCube 3 := ⟨c, q.orientation.trans R.symm⟩
  have coord (p : Point 3) : r.coord p = q.coord (normalizePoint σ flip p) := by
    have hd : R (WithLp.toLp 2 (p - c)) = WithLp.toLp 2 (normalizePoint σ flip p - q.center) := by
      ext i
      change sign i ((p - c) (σ.symm i)) = normalizePoint σ flip p i - q.center i
      cases hf : flip i <;> simp [sign, c, normalizePoint, hf]
      ring
    change (q.orientation.symm (R (WithLp.toLp 2 (p - c)))).ofLp = _
    rw [hd]
    rfl
  have membership (p : Point 3) : p ∈ r.closedTile ↔ normalizePoint σ flip p ∈ q.closedTile := by
    simp only [UnitCube.mem_closedTile, coord]
  have parallel : ParallelEdge q → ParallelEdge r := by
    rintro ⟨i, j, hij⟩
    refine ⟨σ.symm i, j, fun p => ?_⟩
    rw [coord, hij]
    have eq : 3 - p (σ.symm i) - q.center i = -(p (σ.symm i) - (3 - q.center i)) := by ring
    cases hi : flip i <;> simp [r, c, normalizePoint, hi, eq, abs_sub_comm]
  have hr : r.closedTile ⊆ container 3 3 := by
    intro p hp
    obtain ⟨hl, hu⟩ := hq ((membership p).mp hp)
    have bounds (i : Fin 3) : 0 ≤ p i ∧ p i ≤ 3 := by
      have low : 0 ≤ normalizePoint σ flip p (σ i) := hl (σ i)
      have high : normalizePoint σ flip p (σ i) ≤ 3 := hu (σ i)
      cases hf : flip (σ i) <;> simp [normalizePoint, hf] at low high <;> constructor <;> linarith
    exact ⟨fun i => (bounds i).1, fun i => (bounds i).2⟩
  obtain ⟨p, hp, hit⟩ := h r (parallel hpq) hr
  exact ⟨_, Finset.mem_image_of_mem _ hp, (membership p).mp hit⟩


structure Test where
  c : ℝ
  s : ℝ
  a : ℝ
  b : ℝ
  z : ℝ
  unit : c ^ 2 + s ^ 2 = 1
  xWall : |a| + (|c| + |s|) / 2 ≤ 3 / 2
  yWall : |b| + (|c| + |s|) / 2 ≤ 3 / 2
  zWall : |z| ≤ 1

def Test.hit (r : Test) (x y z : ℝ) : Prop :=
  |r.c * (x - r.a) - r.s * (y - r.b)| ≤ 1 / 2 ∧
    |r.s * (x - r.a) + r.c * (y - r.b)| ≤ 1 / 2 ∧ |z - r.z| ≤ 1 / 2

private theorem Test.bounds (r : Test) {x y z} (h : r.hit x y z) :
    |x| ≤ 3 / 2 ∧ |y| ≤ 3 / 2 ∧ |z| ≤ 3 / 2 := by
  let u := r.c * (x - r.a) - r.s * (y - r.b)
  let v := r.s * (x - r.a) + r.c * (y - r.b)
  have hu : |u| ≤ 1 / 2 := h.1
  have hv : |v| ≤ 1 / 2 := h.2.1
  have e : x = r.a + (r.c * u + r.s * v) := by
    unfold u v
    linear_combination (r.a - x) * r.unit
  have f : y = r.b + (r.c * v - r.s * u) := by
    unfold u v
    linear_combination (r.b - y) * r.unit
  refine ⟨?_,?_,?_⟩
  · rw [e]
    apply (abs_add_le ..).trans
    have hx := abs_add_le (r.c * u) (r.s * v)
    rw [abs_mul, abs_mul] at hx
    linarith only [hx, r.xWall, mul_le_mul_of_nonneg_left hu (abs_nonneg r.c),
      mul_le_mul_of_nonneg_left hv (abs_nonneg r.s)]
  · rw [f]
    apply (abs_add_le ..).trans
    have hy := abs_sub (r.c * v) (r.s * u)
    rw [abs_mul, abs_mul] at hy
    linarith only [hy, r.yWall, mul_le_mul_of_nonneg_left hv (abs_nonneg r.c),
      mul_le_mul_of_nonneg_left hu (abs_nonneg r.s)]
  · rw [abs_le]
    constructor <;> linarith [abs_le.mp h.2.2, abs_le.mp r.zWall]

theorem AxialCover.test {S : Finset (Point 3)} (h : AxialCover S) (r : Test) :
    ∃ p ∈ S, r.hit (p 0 - 3 / 2) (p 1 - 3 / 2) (p 2 - 3 / 2) := by
  let q := Planar.square (.ofCosSin r.c r.s r.unit) ![r.a + 3 / 2, r.b + 3 / 2]
  let t := q.product (⟨fun _ => r.z + 3 / 2, .refl ℝ _⟩ : UnitCube 1)
  have hit (p : Point 3) (hp : p ∈ t.closedTile) :
      r.hit (p 0 - 3 / 2) (p 1 - 3 / 2) (p 2 - 3 / 2) := by
    obtain ⟨hs, hz⟩ := UnitCube.mem_closedTile_product.mp hp
    have hh := (Planar.mem_square ..).mp hs
    have hx : |r.c * p 0 - r.s * p 1 - (r.c * (r.a + 3 / 2) - r.s * (r.b + 3 / 2))| ≤ 1 / 2 := hh 0
    have hy : |r.s * p 0 + r.c * p 1 - (r.s * (r.a + 3 / 2) + r.c * (r.b + 3 / 2))| ≤ 1 / 2 := hh 1
    have ht : |p 2 - (r.z + 3 / 2)| ≤ 1 / 2 := UnitCube.mem_closedTile.mp hz 0
    unfold Test.hit
    ring_nf at hx hy ht ⊢
    exact ⟨hx, hy, ht⟩
  have fits : t.closedTile ⊆ container 3 3 := by
    intro p hp
    obtain ⟨hx, hy, hz⟩ := r.bounds (hit p hp)
    constructor <;> intro i <;> fin_cases i <;> dsimp <;>
      linarith [abs_le.mp hx, abs_le.mp hy, abs_le.mp hz]
  obtain ⟨p, hp, hq⟩ := h t (parallel_product q _) fits
  exact ⟨p, hp, hit p hq⟩

end SquarePacking.Piercing.SideThree.Twenty
