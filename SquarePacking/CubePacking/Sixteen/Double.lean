module

public import SquarePacking.CubePacking.Sixteen.Balance

/-! # Four signed views for the repeated midpoint pair -/

@[expose] public section
noncomputable section
namespace SquarePacking.CubePacking.Sixteen
open Seventeen

open Finset

def DoubleAt (s : View) (i : Fin 12) (t : UnitCube) : Prop :=
  mids t = {edgeAt s (edgeLabel 7), edgeAt s (edgeLabel i)} ∧ (faceHits t).card ≤ 1

/-- Labels 0 and 2 are skew and antipodal. Label 4 is opposite on
the same face. Only label 10 shares an endpoint with 7. -/
private theorem pair_views : ∀ e g : Edge, e ≠ g → ∃ s : View,
    edgeAt s (edgeLabel 7) = e ∧
    (edgeAt s (edgeLabel 10) = g ∨ edgeAt s (edgeLabel 4) = g ∨
      edgeAt s (edgeLabel 0) = g ∨ edgeAt s (edgeLabel 2) = g) := by
  decide +kernel

variable {q : Tiles}

theorem Position.double_view (one : repeats q = 1) (b : onRepeat q ≤ 1) :
    ∃ s i a, (i = 10 ∨ i = 4 ∨ i = 0 ∨ i = 2) ∧ DoubleAt s i (q a) := by
  have positive : 0 < ∑ i, repeated q i := by change 0 < repeats q; omega
  obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero positive.ne'
  have le := (single_le_sum (f := repeated q) (fun _ _ => Nat.zero_le _) (mem_univ a)).trans one.le
  have size : (mids (q a)).card = 2 := by unfold repeated at *; omega
  have ba := (single_le_sum (f := fun t => if repeated q t = 0 then 0 else (faceHits (q t)).card)
    (fun _ _ => Nat.zero_le _) (mem_univ a)).trans b
  simp only [ha, ↓reduceIte] at ba
  obtain ⟨e, g, ne, he⟩ := card_eq_two.mp size
  obtain ⟨s, hs, choices⟩ := pair_views e g ne
  refine ⟨s, ?_⟩
  rcases choices with h | h | h | h
  · exact ⟨10, a, by decide, by rw [hs, h]; exact he, ba⟩
  · exact ⟨4, a, by decide, by rw [hs, h]; exact he, ba⟩
  · exact ⟨0, a, by decide, by rw [hs, h]; exact he, ba⟩
  · exact ⟨2, a, by decide, by rw [hs, h]; exact he, ba⟩


private def drift (m : Edge) (j : Direction) : ℤ :=
  if j = along m then 0 else if (base m).val.testBit j.val then 1 else -1

private def faceDrift (f : Face) (j : Direction) : ℤ :=
  if j.val = f.val / 2 then (if f.val % 2 = 1 then 1 else -1) else 0

private theorem opposite_average (s : View) :
    (1 / 2 : ℝ) • midpoint s (edgeLabel 7) + (1 / 2 : ℝ) • midpoint s (edgeLabel 4) =
      facePoint (faceAt s 1) := by
  have labels : ∀ u j, drift (edgeAt u (edgeLabel 7)) j + drift (edgeAt u (edgeLabel 4)) j =
      2 * faceDrift (faceAt u 1) j := by decide +kernel
  funext j
  have mid (e) : midpoint s e j = 3 / 2 + (drift (edgeAt s e) j : ℝ) / 2 := by
    simp only [Seventeen.midpoint, edgePoint, drift, sign]
    split_ifs <;> norm_num
  have face (f) : facePoint f j = 3 / 2 + (faceDrift f j : ℝ) / 2 := by
    simp only [facePoint, faceDrift]
    split_ifs <;> norm_num
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mid, face]
  have h := labels s j
  have c : (drift (edgeAt s (edgeLabel 7)) j : ℝ) + drift (edgeAt s (edgeLabel 4)) j =
        2 * faceDrift (faceAt s 1) j := by
    exact_mod_cast h
  linarith

theorem DoubleAt.opposite_centre {s t} (d : DoubleAt s 4 t) :
    Seventeen.onFace t (faceAt s 1) := by
  have hits (i : Fin 12) (h : i = 7 ∨ i = 4) : midpoint s (edgeLabel i) ∈ t.closedTile := by
    apply mem_mids.mp
    rw [d.1]
    rcases h with rfl | rfl <;> simp
  unfold Seventeen.onFace
  rw [← opposite_average]
  exact convex_tile _ (hits 7 (by decide)) (hits 4 (by decide))
    (by norm_num) (by norm_num) (by norm_num)

theorem repeat_positive {a : Fin 16} {f : Face} (size : 2 ≤ (mids (q a)).card)
    (centre : Seventeen.onFace (q a) f) : 1 ≤ onRepeat q := by
  classical
  have count := card_pos.mpr (show (faceHits (q a)).Nonempty from
    ⟨f, mem_filter.mpr ⟨mem_univ _, centre⟩⟩)
  have sum := single_le_sum (f := fun i => if repeated q i = 0 then 0 else (faceHits (q i)).card)
    (fun _ _ => Nat.zero_le _) (mem_univ a)
  rw [ite_eq_right (show repeated q a ≠ 0 by unfold repeated; omega)] at sum
  exact count.trans_le sum

theorem Census.full (P : Position q) (C : Census q) (five : (misses q).card = 5)
    (b : Budgets q) (positive : 1 ≤ onRepeat q) (f : Face) : (C.c f).total = 5 := by
  obtain ⟨one, _, six⟩ := C.saturated P five b
  have lo := C.bounds.1
  by_contra h
  have strict : (∑ j, (C.c j).total) < ∑ _ : Face, (5 : ℕ) :=
    sum_lt_sum (fun j _ => (C.c j).capacity)
      ⟨f, mem_univ _, lt_of_le_of_ne (C.c f).capacity h⟩
  change (∑ j, (C.c j).total) < 30 at strict
  omega

end SquarePacking.CubePacking.Sixteen
