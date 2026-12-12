module

public import SquarePacking.CubePacking.Seventeen.Marks
public import SquarePacking.CubePacking.Seventeen.Orientation.Cover
import Mathlib.Data.Fin.Tuple.Sort

/-! # Returning the ordered incidence estimates to the physical marks -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Seventeen

open TwentyTwo

def radial (v : Vertex) (a : Point3) (i : Direction) : ℝ := sign v i * (a i - 3 / 2)

@[simp] theorem radial_shift (v : Vertex) (i j : Direction) :
    radial v (shifted v i) j = if j = i then 1 / 2 else 3 / 5 := by
  simp only [radial, shifted, sign]
  split_ifs <;> ring

@[simp] theorem radial_reverse (v : Vertex) (i j : Direction) :
    radial v (shifted (other v i) i) j = if j = i then -(1 / 2) else 3 / 5 := by
  have h : ∀ v i j, (other v i).val.testBit j.val =
      if j = i then !(v.val.testBit j.val) else v.val.testBit j.val := by decide +kernel
  simp only [radial, shifted, sign, h]
  by_cases he : j = i <;> cases v.val.testBit j.val <;> simp [he]

@[simp] theorem radial_face (v : Vertex) (i j : Direction) :
    radial v (facePoint (side v i)) j = if j = i then 1 / 2 else 0 := by
  have h : ∀ v i, (side v i).val / 2 = i.val ∧
    ((side v i).val % 2 = 1 ↔ v.val.testBit i.val = true) := by decide +kernel
  simp only [radial, facePoint, (h v i).1, (h v i).2, Fin.val_inj]
  by_cases he : j = i
  · subst j
    simp only [sign, ↓reduceIte]
    split <;> ring
  · simp [he]

@[simp] theorem radial_edge (v : Vertex) (i j : Direction) :
    radial v (edgePoint (edge v i)) j = if j = i then 0 else 1 / 2 := by
  have h : ∀ v i j, along (edge v i) = i ∧
      (j ≠ i → (base (edge v i)).val.testBit j.val = v.val.testBit j.val) := by decide +kernel
  simp only [radial, edgePoint, (h v i j).1]
  by_cases he : j = i
  · simp [he]
  · simp only [sign, (h v i j).2 he, ite_eq_right he]
    split <;> ring

/-- A signed permutation sorting the absolute centre coordinates. -/
structure Chart (q : UnitCube) where
  p : Equiv.Perm Direction
  v : Vertex
  positive : ∀ i, radial v q.center i = |q.center i - 3 / 2|
  sorted : Antitone (radial v q.center ∘ p)

namespace Chart
variable {q : UnitCube} (C : Chart q)

theorem exists_chart (q : UnitCube) : Nonempty (Chart q) := by
  have allSigns : ∀ b : Direction → Bool, ∃ v : Vertex, ∀ i : Direction,
      v.val.testBit i.val = b i := by decide +kernel
  obtain ⟨v, hv⟩ := allSigns fun i => decide (0 ≤ q.center i - 3 / 2)
  refine ⟨⟨Tuple.sortDesc (radial v q.center), v, ?_, Tuple.antitone_sortDesc _⟩⟩
  intro i
  simp only [radial, sign, hv, decide_eq_true_eq]
  split
  · next h => rw [abs_of_nonneg h, one_mul]
  · next h => rw [abs_of_neg (lt_of_not_ge h), neg_one_mul]

def matrix : Mat := fun i j => sign C.v (C.p i) * q.heightRow (C.p i) j
def x := radial C.v q.center (C.p 0)
def y := radial C.v q.center (C.p 1)
def z := radial C.v q.center (C.p 2)

theorem ordered (hq : q.closedTile ⊆ container 3) : Ordered C.matrix C.x C.y C.z := by
  have hw (i : Direction) :
      radial C.v q.center (C.p i) ≤ 1 / 2 + margin C.matrix i := by
    have hb := HypercubePacking.UnitCube.height_center_bounds q hq (C.p i)
    change width q.heightRow (C.p i) / 2 ≤ q.center (C.p i) ∧
      q.center (C.p i) ≤ 3 - width q.heightRow (C.p i) / 2 at hb
    have he : |sign C.v (C.p i)| = 1 := by unfold sign; split <;> norm_num
    have eq : width C.matrix i = width q.heightRow (C.p i) := by
      simp [width, matrix, abs_mul, he]
    rw [C.positive, margin, eq, abs_le]
    constructor <;> linarith only [hb.1, hb.2]
  refine ⟨?_, by rw [z, C.positive]; exact abs_nonneg _,
    C.sorted (by decide : (1 : Direction) ≤ 2), C.sorted (by decide : (0 : Direction) ≤ 1),
    hw _, hw _, hw _⟩
  apply frame_of_rows
  intro i k
  calc
    _ = sign C.v (C.p i) * sign C.v (C.p k) *
        (∑ j, q.heightRow (C.p i) j * q.heightRow (C.p k) j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold matrix
      ring
    _ = _ := by
      rw [(tile_frame q).rows]
      by_cases h : i = k
      · subst k
        simp only [sign, ↓reduceIte]
        split <;> norm_num
      · simp [h]

theorem mem (a : Point3) (h : Inside C.matrix
    (C.x - radial C.v a (C.p 0)) (C.y - radial C.v a (C.p 1))
    (C.z - radial C.v a (C.p 2))) : a ∈ q.closedTile := by
  apply (inside_iff_mem q _).mp
  intro j
  have he : (∑ i, q.heightRow i j * (a i - q.center i)) =
      -(∑ i, C.matrix i j * (radial C.v q.center (C.p i) - radial C.v a (C.p i))) := by
    rw [← Equiv.sum_comp C.p (fun i => q.heightRow i j * (a i - q.center i)),
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold matrix radial sign
    split <;> ring
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at he
  rw [he, abs_neg]
  exact h j

theorem on_face (h : Inside C.matrix (C.x - 1 / 2) C.y C.z) :
    onFace q (side C.v (C.p 0)) := by
  apply C.mem
  simpa [radial_face] using h

theorem on_shift (h : ShiftHit C.matrix C.x C.y C.z) :
    ∃ v, (v = C.v ∨ v = other C.v (C.p 2)) ∧ shifted v (C.p 2) ∈ q.closedTile := by
  rcases h with h | h
  · refine ⟨C.v, .inl rfl, C.mem _ ?_⟩
    simpa using h
  · refine ⟨_, .inr rfl, C.mem _ ?_⟩
    simpa [sub_neg_eq_add] using h

theorem hit (h : LightHit C.matrix C.x C.y C.z) : (light q).Nonempty := by
  rcases h with h | h
  · exact ⟨.inl _, mem_light.mpr (C.on_face h)⟩
  · obtain ⟨v, _, hv⟩ := C.on_shift h
    exact ⟨.inr (v, C.p 2), mem_light.mpr hv⟩

theorem three (v : Vertex) (hv : shifted v (C.p 2) ∈ q.closedTile)
    (h : OtherShifts C.matrix C.x C.y C.z) : 3 ≤ (light q).card := by
  have ha : shifted C.v (C.p 0) ∈ q.closedTile := by
    apply C.mem
    simpa using h.1
  have hb : shifted C.v (C.p 1) ∈ q.closedTile := by
    apply C.mem
    simpa using h.2
  let f : Direction → Light := fun i => .inr (if i = 2 then v else C.v, C.p i)
  have inj : Function.Injective f := by
    intro a b he
    exact C.p.injective (congrArg Prod.snd (Sum.inr.inj he))
  have hm (i : Direction) : f i ∈ light q := by
    apply mem_light.mpr
    fin_cases i
    · exact ha
    · exact hb
    · exact hv
  simpa only [Direction, Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_le_of_injective (fun i => (⟨f i, hm i⟩ : ↥(light q)))
      (fun _ _ he => inj (congrArg Subtype.val he))

theorem pair (o : Ordered C.matrix C.x C.y C.z) (hit : LightHit C.matrix C.x C.y C.z)
    (hn : ∀ f, ¬onFace q f) (hc : (light q).card ≤ 2) :
    ∃ v, shifted v (C.p 2) ∈ q.closedTile ∧ edgePoint (edge v (C.p 2)) ∈ q.closedTile ∧
      ∀ j, j ≠ C.p 2 → |q.center (C.p 2) - 3 / 2| ≤ radial v q.center j := by
  have hm : ¬ Inside C.matrix (C.x - 1 / 2) C.y C.z := fun h => hn _ (C.on_face h)
  obtain ⟨v, he, hv⟩ := C.on_shift (hit.resolve_left hm)
  have ha := (o.edge_or_shifts hm).resolve_right (fun h => by
    have := C.three v hv h
    omega)
  have hed : edge C.v (C.p 2) = edge v (C.p 2) := by
    rcases he with rfl | rfl
    · rfl
    · exact (edge_other ..).symm
  refine ⟨v, hv, ?_, ?_⟩
  · rw [← hed]
    apply C.mem
    simpa using ha
  intro j hj
  have heq : radial v q.center j = radial C.v q.center j := by
    rcases he with rfl | rfl
    · rfl
    · have h : ∀ v i j, j ≠ i → (other v i).val.testBit j.val = v.val.testBit j.val :=
        by decide +kernel
      simp only [radial, sign, h _ _ _ hj]
  rw [heq, ← C.positive]
  obtain ⟨i, rfl⟩ := C.p.surjective j
  exact C.sorted (by fin_cases i <;> decide : i ≤ 2)

end Chart

/-- Inside the central cube the light-mark claim needs no orientation test. -/
theorem inner_hit (q : UnitCube) (hq : q.closedTile ⊆ container 3)
    (hc : ∀ i, |q.center i - 3 / 2| ≤ 1 / 2) : (light q).Nonempty := by
  obtain ⟨C⟩ := Chart.exists_chart q
  apply C.hit
  apply (C.ordered hq).inner_light
  rw [Chart.x, C.positive]
  exact hc _

/-- Every tile contains one of the six face centres or 24 shifted vertices. -/
theorem light_hit (q : UnitCube)
    (hq : q.closedTile ⊆ container 3) :
    (light q).Nonempty := by
  obtain ⟨C⟩ := Chart.exists_chart q
  exact C.hit (C.ordered hq).light_hit

end SquarePacking.CubePacking.Seventeen
