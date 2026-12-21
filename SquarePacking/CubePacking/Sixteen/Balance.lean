module

public import SquarePacking.CubePacking.Sixteen.Roles

/-! # Equality in the face and light budgets, tile by tile -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Sixteen
open Seventeen

open Finset

variable {q : Tiles} {r : Fin 16 → Role}

def Role.grouped : Role → ℕ
  | .group .. => 1
  | _ => 0

/-- The charges require at least this many face centres in this tile.
For a double owner we use the actual number. -/
def Role.required (a : Role) (t : UnitCube) :=
  (∑ f, a.assignment f) + 2 * a.pair + 3 * a.central +
    (if (mids t).card - 1 = 0 then 0 else (faceHits t).card)

private theorem local_cost (a : Allocation q r) (i : Fin 16) :
    2 * (r i).grouped + (r i).pair ≤ extra q i := by
  have h := a i
  unfold extra
  cases eq : r i <;> rw [eq] at h <;> simp only [Role.grouped, Role.pair]
  case group v j =>
    let g : Direction → Light := fun k => .inr (v, k)
    have sub : univ.image g ⊆ light (q i) :=
      image_subset_iff.mpr fun k _ => mem_light.mpr (h.2 k)
    have inj : Function.Injective g := fun _ _ eq => congrArg Prod.snd (Sum.inr.inj eq)
    have size := card_le_card sub
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin] at size
    simp [misses, h.1]
    omega
  case paired e =>
    obtain ⟨hm, f, l, ne, hf, hl⟩ := h
    have sub : ({.inl (faceAt front f), .inl (faceAt front l)} : Finset Light) ⊆ light (q i) :=
      insert_subset (mem_light.mpr hf) (singleton_subset_iff.mpr (mem_light.mpr hl))
    have size := card_le_card sub
    simp [(face_injective front).ne ne] at size
    simp [misses, hm]
    omega
  all_goals omega

/-- A grouped edge costs two spare shifts and a pair costs one spare centre. -/
theorem Allocation.spare (a : Allocation q r) (b : Budgets q) :
    2 * ∑ i, (r i).grouped + ∑ i, (r i).pair ≤ 14 - 2 * (misses q).card := by
  have h := sum_le_sum (s := univ) fun i _ => local_cost a i
  rw [sum_add_distrib, ← mul_sum] at h
  have := b.light
  omega

theorem FaceCounts.equality (a : Allocation q r) (h : FaceCounts q r)
    (m : (misses q).card ∈ Set.Icc 4 5) (b : Budgets q) (P : Position q) :
    (∀ i, (r i).required (q i) = (faceHits (q i)).card) ∧
    (∑ f, (h.c f).total) = 26 + (misses q).card + onRepeat q - 2 * repeats q := by
  let C := h.census a
  have bound := C.bounds
  have total : (∑ f, (C.c f).total) + 2 * repeats q =
      26 + (misses q).card + onRepeat q := by
    rcases (show (misses q).card = 4 ∨ (misses q).card = 5 from by
        obtain ⟨l,u⟩ := m; omega) with four | five
    · have := C.four P four b
      omega
    obtain ⟨one, atMost, _⟩ := C.saturated P five b
    by_cases zero : onRepeat q = 0
    · obtain ⟨f, hf⟩ := C.common one zero
      have strict : (∑ g, (C.c g).total) < ∑ _ : Face, (5 : ℕ) :=
        sum_lt_sum (fun g _ => (C.c g).capacity) ⟨f, mem_univ _, by omega⟩
      change (∑ g, (C.c g).total) < 30 at strict
      omega
    omega
  refine ⟨fun i => ?_, ?_⟩
  · have lower (j) : (r j).required (q j) ≤ (faceHits (q j)).card :=
      (Role.costs (a j)).2.2
    by_contra ne
    have lt : (∑ j, (r j).required (q j)) < used q :=
      sum_lt_sum (fun j _ => lower j) ⟨i, mem_univ _, lt_of_le_of_ne (lower i) ne⟩
    unfold Role.required at lt
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_comm] at lt
    simp_rw [← h.assigned] at lt
    change (∑ f, (C.c f).assigned) + 2 * C.pairs + 3 * C.central + onRepeat q < used q at lt
    have corners := C.corners
    have edges := C.edges
    have used_le := P.face_budget
    simp only [Charges.total, sum_add_distrib] at total edges
    omega
  · change (∑ f, (C.c f).total) = _
    omega

end SquarePacking.CubePacking.Sixteen
