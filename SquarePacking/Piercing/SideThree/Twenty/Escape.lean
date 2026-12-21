module

public import SquarePacking.Piercing.Planar.Frame
public import SquarePacking.HypercubePacking.Product
import Mathlib.Tactic.FunProp

/-! # An escaping cube for the two-face layouts of nineteen marks

The origin of the working diagram is the centre of the library's box [0,3]³.
Use the half-angle parameter of a rotation about the third axis. In the
rotating frame translate the centre by (δ sin θ, 2 sin θ, 0). This gives the
same first-order motion as the one in the geometric argument.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open SquarePacking.HypercubePacking

namespace SquarePacking.Piercing.SideThree.Twenty

/-- One of the intrinsic coordinates is a signed ambient coordinate.
Equivalently, the corresponding cube edges are coordinate-parallel. -/
def ParallelEdge (q : UnitCube 3) : Prop :=
  ∃ i j, ∀ p, |q.coord p j| = |p i - q.center i|

theorem parallel_product (q : UnitCube 2) (z : ℝ) :
    ParallelEdge (q.product (⟨fun _ => z, .refl ℝ _⟩ : UnitCube 1)) := by
  refine ⟨2, Fin.natAdd 2 (0 : Fin 1), fun p => ?_⟩
  rw [UnitCube.product_coord_right]
  rfl

private def sine (t : ℝ) := 2 * t / (1 + t ^ 2)
private def cosine (t : ℝ) := 1 - t * sine t

private theorem unit_angle (t : ℝ) : cosine t ^ 2 + sine t ^ 2 = 1 := by
  unfold cosine sine
  field_simp
  ring

private def frame (t : ℝ) : Planar.Frame :=
  .ofCosSin (cosine t) (-sine t) (by simpa using unit_angle t)

private def centre (δ t : ℝ) : Point 2 :=
  let c := cosine t
  let s := sine t
  ![3 / 2 + δ * s * c - 2 * s * s, 3 / 2 + δ * s * s + 2 * s * c]

private def axialInterval : UnitCube 1 := ⟨fun _ => 3 / 2, .refl ℝ _⟩

private def moving (δ t : ℝ) : UnitCube 3 :=
  (Planar.square (frame t) (centre δ t)).product axialInterval

private def xCoord (δ t x y : ℝ) := x + sine t * (y - δ - t * x)
private def yCoord (t x y : ℝ) := y - sine t * (x + 2 + t * y)

private theorem mem_moving (δ t : ℝ) (p : Point 3) :
    p ∈ (moving δ t).closedTile ↔
    |xCoord δ t (p 0 - 3 / 2) (p 1 - 3 / 2)| ≤ 1 / 2 ∧
    |yCoord t (p 0 - 3 / 2) (p 1 - 3 / 2)| ≤ 1 / 2 ∧ |p 2 - 3 / 2| ≤ 1 / 2 := by
  rw [moving, UnitCube.mem_closedTile_product, Planar.mem_square, Fin.forall_fin_two,
    UnitCube.mem_closedTile, Fin.forall_fin_one]
  let c := cosine t
  let s := sine t
  change (|c * p 0 - -s * p 1 - (c * (3 / 2 + δ * s * c - 2 * s * s) -
    -s * (3 / 2 + δ * s * s + 2 * s * c))| ≤ 1 / 2 ∧
    |-s * p 0 + c * p 1 - (-s * (3 / 2 + δ * s * c - 2 * s * s) +
    c * (3 / 2 + δ * s * s + 2 * s * c))| ≤ 1 / 2) ∧ |p 2 - 3 / 2| ≤ 1 / 2 ↔ _
  have hc : c = 1 - t * s := rfl
  have hu : c ^ 2 + s ^ 2 = 1 := unit_angle t
  have hx : c * p 0 - -s * p 1 - (c * (3 / 2 + δ * s * c - 2 * s * s) -
      -s * (3 / 2 + δ * s * s + 2 * s * c)) = xCoord δ t (p 0 - 3 / 2) (p 1 - 3 / 2) := by
    change _ = _ + s * _
    linear_combination -(δ * s) * hu + (p 0 - 3 / 2) * hc
  have hy : -s * p 0 + c * p 1 - (-s * (3 / 2 + δ * s * c - 2 * s * s) +
      c * (3 / 2 + δ * s * s + 2 * s * c)) = yCoord t (p 0 - 3 / 2) (p 1 - 3 / 2) := by
    change _ = _ - s * _
    linear_combination -(2 * s) * hu + (p 1 - 3 / 2) * hc
  rw [hx, hy, and_assoc]

private theorem near_zero {f : ℝ → ℝ} {b : ℝ} (hf : ContinuousAt f 0) (hb : f 0 < b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < b :=
  (hf.eventually_lt continuousAt_const hb).filter_mono nhdsWithin_le_nhds

private theorem moving_contained (δ : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (moving δ t).closedTile ⊆ container 3 3 := by
  have hc (i : Fin 2) : ∀ᶠ t in 𝓝[>] (0 : ℝ), |centre δ t i - 3 / 2| < 1 / 2 := by
    apply near_zero
    · fin_cases i <;> dsimp [centre, cosine, sine] <;> fun_prop (disch := positivity)
    · fin_cases i <;> norm_num [centre, sine, cosine]
  filter_upwards [hc 0, hc 1] with t hx hy
  intro p hp
  obtain ⟨hs, hz⟩ := UnitCube.mem_closedTile_product.mp hp
  have xy (i : Fin 2) := Planar.square_distance hs i
  have h₀ := abs_le.mp (xy 0)
  have h₁ := abs_le.mp (xy 1)
  have h₂ := abs_le.mp ((mem_moving δ t p).mp hp).2.2
  change -(1 / 2 : ℝ) ≤ _ ∧ _ ≤ 1 / 2 at h₂
  change -1 ≤ p 0 - centre δ t 0 ∧ p 0 - centre δ t 0 ≤ 1 at h₀
  change -1 ≤ p 1 - centre δ t 1 ∧ p 1 - centre δ t 1 ≤ 1 at h₁
  obtain ⟨xl, xu⟩ := abs_lt.mp hx
  obtain ⟨yl, yu⟩ := abs_lt.mp hy
  constructor <;> intro i <;> fin_cases i <;> dsimp <;> linarith

/-- Coordinates relative to the middle of the box. Only marks in the
central closed unit cube constrain a sufficiently small perturbation. -/
def TwoFaceLayout (S : Finset (Point 3)) : Prop :=
  ∀ p ∈ S, (∀ i, |p i - 3 / 2| ≤ 1 / 2) →
    p 1 = 1 ∨ (p 0 = 1 ∧ p 1 < 2) ∨ (p 0 = 2 ∧ p 1 = 2)

private theorem eventually_missed (δ : ℝ) (hδ : δ < 1 / 2) (p : Point 3)
    (cut : p 1 - 3 / 2 < 1 / 2 → p 1 - 3 / 2 < δ)
    (layout : (∀ i, |p i - 3 / 2| ≤ 1 / 2) →
      p 1 = 1 ∨ (p 0 = 1 ∧ p 1 < 2) ∨ (p 0 = 2 ∧ p 1 = 2)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), p ∉ (moving δ t).closedTile := by
  let x := p 0 - 3 / 2
  let y := p 1 - 3 / 2
  simp only [mem_moving]
  by_cases central : ∀ i, |p i - 3 / 2| ≤ 1 / 2
  · have s_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < sine t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < t at ht
      unfold sine
      positivity
    rcases layout central with bottom | ⟨left, below⟩ | ⟨right, top⟩
    · have hy : y = -(1 / 2) := by dsimp [y]; linarith
      have hx : -(1 / 2) ≤ x := (abs_le.mp (central 0)).1
      have he := near_zero (f := fun t => -(x + 2 + t * y)) (b := 0) (by fun_prop) (by linarith)
      filter_upwards [he, s_pos] with t ht hs
      rintro ⟨_, hit, _⟩
      have hl := (abs_le.mp hit).1
      change -(1 / 2) ≤ y - sine t * (x + 2 + t * y) at hl
      linarith [mul_pos hs (show 0 < x + 2 + t * y by linarith)]
    · have hx : x = -(1 / 2) := by dsimp [x]; linarith
      have hy : y < δ := cut (by linarith)
      have he := near_zero (f := fun t => y - δ - t * x) (b := 0) (by fun_prop) (by linarith)
      filter_upwards [he, s_pos] with t ht hs
      rintro ⟨hit, _⟩
      have hl := (abs_le.mp hit).1
      change -(1 / 2) ≤ x + sine t * (y - δ - t * x) at hl
      linarith [mul_neg_of_pos_of_neg hs ht]
    · have hx : x = 1 / 2 := by dsimp [x]; linarith
      have hy : y = 1 / 2 := by dsimp [y]; linarith
      have he := near_zero (f := fun t => -(y - δ - t * x)) (b := 0) (by fun_prop) (by linarith)
      filter_upwards [he, s_pos] with t ht hs
      rintro ⟨hit, _⟩
      have hu := (abs_le.mp hit).2
      change x + sine t * (y - δ - t * x) ≤ 1 / 2 at hu
      linarith [mul_pos hs (show 0 < y - δ - t * x by linarith)]
  · by_cases hz : |p 2 - 3 / 2| ≤ 1 / 2
    · by_cases hx : |x| ≤ 1 / 2
      · have hy : 1 / 2 < |y| := by
          by_contra! h
          apply central
          intro i
          fin_cases i
          · exact hx
          · exact h
          · exact hz
        have he := near_zero (f := fun t => -|yCoord t x y|) (b := -(1 / 2))
          (by unfold yCoord sine; fun_prop (disch := positivity))
          (by simpa [yCoord, sine] using neg_lt_neg hy)
        exact he.mono fun _ h hit => (not_lt_of_ge hit.2.1) (neg_lt_neg_iff.mp h)
      · have he := near_zero (f := fun t => -|xCoord δ t x y|) (b := -(1 / 2))
          (by unfold xCoord sine; fun_prop (disch := positivity))
          (by simpa [xCoord, sine] using neg_lt_neg (lt_of_not_ge hx))
        exact he.mono fun _ h hit => (not_lt_of_ge hit.1) (neg_lt_neg_iff.mp h)
    · exact Eventually.of_forall fun _ hit => hz hit.2.2

/-- A translated rotation about the third axis, times the fixed interval
[1,2], misses every mark of any finite normalized two-face layout. -/
theorem parallel_escape {S : Finset (Point 3)} (layout : TwoFaceLayout S) :
    ∃ q : UnitCube 3, ParallelEdge q ∧ q.closedTile ⊆ container 3 3 ∧
      ∀ p ∈ S, p ∉ q.closedTile := by
  have cut : ∀ᶠ δ in 𝓝[<] (1 / 2 : ℝ), ∀ p ∈ S, p 1 - 3 / 2 < 1 / 2 → p 1 - 3 / 2 < δ := by
    rw [eventually_all_finset]
    intro p _
    by_cases h : p 1 - 3 / 2 < 1 / 2
    · exact ((eventually_gt_nhds h).filter_mono nhdsWithin_le_nhds).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => (h h').elim
  have below : ∀ᶠ δ in 𝓝[<] (1 / 2 : ℝ), δ < 1 / 2 := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hc⟩ := (below.and cut).exists
  have misses : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p ∈ S, p ∉ (moving δ t).closedTile :=
    (eventually_all_finset S).mpr fun p hp => eventually_missed δ hδ p (hc p hp) (layout p hp)
  obtain ⟨t, fits, ht⟩ := ((moving_contained δ).and misses).exists
  exact ⟨moving δ t, parallel_product _ _, fits, ht⟩

theorem two_face_escape {S : Finset (Point 3)} (layout : TwoFaceLayout S) :
    ∃ q : UnitCube 3, q.closedTile ⊆ container 3 3 ∧ ∀ p ∈ S, p ∉ q.closedTile := by
  obtain ⟨q,_,hq,hm⟩ := parallel_escape layout
  exact ⟨q,hq,hm⟩

end SquarePacking.Piercing.SideThree.Twenty
