module

public import SquarePacking.HypercubePacking.Seven.Simplex.Barycentric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The six starting simplices and their closed bisections

Changing from a high vertex to a low one preserves the last six coordinates
of an unnormalized sum, while reducing its total mass. Interpolate across
the first step where the mass reaches one.
-/

@[expose] public section
noncomputable section

open Finset

namespace SquarePacking.HypercubePacking.Seven

/-- The uniform distribution on the first i + 2 coordinates. -/
def low (i : Fin 6) : Vec := fun j =>
  if j ≤ i.succ then 1 / ((i.val : ℝ) + 2) else 0

/-- The first coordinate is 5/6. Distribute the rest over the next i + 1 coordinates. -/
def high (i : Fin 6) : Vec := fun j =>
  if j = 0 then 5 / 6 else if j ≤ i.succ then 1 / (6 * ((i.val : ℝ) + 1)) else 0

/-- Piece k + 1 of the verifier, in the order u₁, …, uₖ₊₁, vₖ₊₁, …, v₆. -/
def roots (k : Fin 6) (j : Axis) : Vec :=
  if h : j.val ≤ k.val then low ⟨j.val, by omega⟩ else high ⟨j.val - 1, by omega⟩

private def gap (p : Vec) (i : Fin 6) :=
  p i.succ - if h : i.val + 2 < 7 then p ⟨_, h⟩ else 0

private def vertex (m : ℕ) (i : Fin 6) := if i.val < m then low i else high i

private def weight (p : Vec) (m : ℕ) (i : Fin 6) :=
  (if i.val < m then (i.val : ℝ) + 2 else 6 * ((i.val : ℝ) + 1)) * gap p i

private theorem weight_nonneg {p : Vec} (hp : Antitone p) (hn : ∀ i, 0 ≤ p i)
    (m : ℕ) (i : Fin 6) : 0 ≤ weight p m i := by
  unfold weight
  apply mul_nonneg
  · split <;> positivity
  · unfold gap
    apply sub_nonneg.mpr
    split
    · apply hp
      change i.val + 1 ≤ i.val + 2
      omega
    · exact hn _

private theorem tails (p : Vec) (r : Fin 6) :
    ∑ i : Fin 6, (if r ≤ i then gap p i else 0) = p r.succ := by
  fin_cases r <;> norm_num [Fin.sum_univ_six, gap, Fin.succ]

private theorem tail_mass (p : Vec) (hs : ∑ i, p i = 1) :
    ∑ i : Fin 6, ((i.val : ℝ) + 1) * gap p i = 1 - p 0 := by
  conv_rhs => rw [← hs]
  norm_num [Axis, Fin.sum_univ_seven, Fin.sum_univ_six, gap, Fin.succ]
  ring

private theorem vertex_mem (k : Fin 6) (m : ℕ) (hm : k.val ≤ m) (hm' : m ≤ k.val + 1)
    (i : Fin 6) : vertex m i ∈ Set.range (roots k) := by
  unfold vertex
  split
  · refine ⟨i.castSucc, ?_⟩
    rw [roots, dite_eq_left (by rw [Fin.val_castSucc]; omega)]
    rfl
  · refine ⟨i.succ, ?_⟩
    rw [roots, dite_eq_right (by rw [Fin.val_succ]; omega)]
    rfl

private def total (p : Vec) (m : ℕ) := ∑ i, weight p m i

/-- All coordinates after the first are fixed as the cut moves from 0 to 6. -/
private theorem coordinate (p : Vec) (hs : ∑ i, p i = 1) (m : ℕ) (j : Axis) :
    (∑ i, weight p m i • vertex m i) j =
      if j = 0 then total p m - (1 - p 0) else p j := by
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  cases j using Fin.cases with
  | zero =>
    rw [ite_eq_left rfl, total, ← tail_mass p hs, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold weight vertex
    split
    · simp only [low, Fin.zero_le, ↓reduceIte]
      field_simp
      ring
    · simp only [high, ↓reduceIte]
      ring
  | succ r =>
    rw [ite_eq_right (Fin.succ_ne_zero _), ← tails p r]
    apply sum_congr rfl
    intro i _
    unfold weight vertex
    split <;> simp only [low, high, Fin.succ_le_succ_iff, Fin.succ_ne_zero, ↓reduceIte] <;>
      split <;> first | exact mul_zero _ | field_simp

private theorem crossing (p : Vec) (hp : Antitone p) (hs : ∑ i, p i = 1)
    (h0 : p 0 ≤ 5 / 6) :
    ∃ k : Fin 6, 1 ≤ total p k.val ∧ total p (k.val + 1) ≤ 1 := by
  have hstart : 1 ≤ total p 0 := by
    simp only [total, weight, Nat.not_lt_zero, ↓reduceIte, mul_assoc, ← mul_sum]
    rw [tail_mass p hs]
    linarith
  have hend : total p 6 ≤ 1 := by
    have e : total p 6 = (1 - p 0) + p 1 := by
      rw [← tail_mass p hs]
      have h₁ : ∑ i, gap p i = p 1 := by simpa using tails p 0
      rw [← h₁, total, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [weight, ite_eq_left i.isLt]
      ring
    rw [e]
    linarith only [hp (by decide : (0 : Axis) ≤ 1)]
  have he : ∃ m : ℕ, total p (m + 1) ≤ 1 := ⟨5, hend⟩
  have hk : Nat.find he ≤ 5 := Nat.find_min' he hend
  refine ⟨⟨Nat.find he, by omega⟩, ?_, Nat.find_spec he⟩
  change 1 ≤ total p (Nat.find he)
  by_cases hz : Nat.find he = 0
  · rwa [hz]
  · have h := Nat.find_min he (show Nat.find he - 1 < Nat.find he by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find he)] at h
    exact le_of_not_ge h

/-- The six initial pieces cover every allowed sorted vector of squared coordinates. -/
theorem roots_cover {p : Vec} (hp : Antitone p) (hn : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (h0 : p 0 ≤ 5 / 6) :
    ∃ k, p ∈ convexHull ℝ (Set.range (roots k)) := by
  obtain ⟨k, hl, hr⟩ := crossing p hp hs h0
  have seg : (1 : ℝ) ∈ segment ℝ (total p k.val) (total p (k.val + 1)) := by
    rw [segment_symm, segment_eq_Icc (hr.trans hl)]
    exact ⟨hr, hl⟩
  obtain ⟨a, b, ha, hb, hab, he⟩ := seg
  change a * total p k.val + b * total p (k.val + 1) = 1 at he
  let w : Fin 6 ⊕ Fin 6 → ℝ := Sum.elim (fun i => a * weight p k.val i)
    (fun i => b * weight p (k.val + 1) i)
  let z : Fin 6 ⊕ Fin 6 → Vec := Sum.elim (vertex k.val) (vertex (k.val + 1))
  have hw : ∑ i, w i = 1 := by
    simpa only [w, total, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← mul_sum] using he
  have hz : ∑ i, w i • z i = p := by
    simp only [w, z, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_smul, ← smul_sum]
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordinate p hs]
    split
    · subst j
      linear_combination he - (1 - p 0) * hab
    · linear_combination p j * hab
  refine ⟨k, hz ▸ ?_⟩
  refine (convex_convexHull ℝ _).sum_mem ?_ hw ?_
  · rintro (i | i) _
    · exact mul_nonneg ha (weight_nonneg hp hn _ _)
    · exact mul_nonneg hb (weight_nonneg hp hn _ _)
  · rintro (i | i) _
    · exact subset_convexHull ℝ _ (vertex_mem k _ le_rfl (Nat.le_succ _) i)
    · exact subset_convexHull ℝ _ (vertex_mem k _ (Nat.le_succ _) le_rfl i)

/-- A point of a simplex has weights on its full vertex list, even with repetitions. -/
theorem barycentric {b : Axis → Vec} {p : Vec} (hp : p ∈ convexHull ℝ (Set.range b)) :
    ∃ w : Vec, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • b i = p := by
  obtain ⟨W, rfl⟩ := Weights.of_mem hp
  refine ⟨W.w, W.nonneg, W.total, ?_⟩
  funext k
  simp [Weights.point, Weights.avg]

/-- Replace vertex i by the midpoint of the edge ij. -/
def bisect (b : Axis → Vec) (i j : Axis) : Axis → Vec :=
  Function.update b i ((1 / 2 : ℝ) • (b i + b j))

private theorem split_two {α : Type} [AddCommMonoid α] {i j : Axis} (hij : i ≠ j) (f : Axis → α) :
    ∑ k, f k = f i + (f j + ∑ k ∈ (univ.erase i).erase j, f k) := by
  rw [add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ _⟩), add_sum_erase _ _ (mem_univ _)]

private theorem bisect_mem (b : Axis → Vec) {i j : Axis} (hij : i ≠ j)
    {w : Vec} (hw : ∀ k, 0 ≤ w k) (hs : ∑ k, w k = 1) (hle : w i ≤ w j) :
    ∑ k, w k • b k ∈ convexHull ℝ (Set.range (bisect b i j)) := by
  let u : Vec := fun k => if k = i then 2 * w i else if k = j then w j - w i else w k
  have hu (k) : 0 ≤ u k := by
    unfold u
    split_ifs
    · exact mul_nonneg (by norm_num) (hw i)
    · exact sub_nonneg.mpr hle
    · exact hw _
  have outside (k) (hk : k ∈ (univ.erase i).erase j) :
      u k = w k ∧ bisect b i j k = b k := by
    obtain ⟨hj, hi⟩ := mem_erase.mp hk
    simp [u, hj, (mem_erase.mp hi).1, bisect]
  have hmass : ∑ k, u k = 1 := by
    rw [split_two hij] at hs ⊢
    rw [sum_congr rfl (fun k hk => (outside k hk).1)]
    simp only [u, hij.symm, ↓reduceIte]
    linarith
  have he : ∑ k, u k • bisect b i j k = ∑ k, w k • b k := by
    rw [split_two hij, split_two hij (fun k => w k • b k)]
    rw [sum_congr rfl (fun k hk => by rw [(outside k hk).1, (outside k hk).2])]
    simp only [u, hij.symm, ↓reduceIte, bisect, Function.update_self,
      Function.update_of_ne hij.symm]
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [← he]
  exact (convex_convexHull ℝ _).sum_mem (fun k _ => hu k) hmass
    (fun k _ => subset_convexHull ℝ _ (Set.mem_range_self k))

/-- The two children cover the parent, including the shared boundary. -/
theorem bisect_cover (b : Axis → Vec) {i j : Axis} (hij : i ≠ j) :
    convexHull ℝ (Set.range b) ⊆ convexHull ℝ (Set.range (bisect b i j)) ∪
      convexHull ℝ (Set.range (bisect b j i)) := by
  intro p hp
  obtain ⟨w, hw, hs, rfl⟩ := barycentric hp
  rcases le_total (w i) (w j) with h | h
  · exact .inl (bisect_mem b hij hw hs h)
  · exact .inr (bisect_mem b hij.symm hw hs h)

end SquarePacking.HypercubePacking.Seven
