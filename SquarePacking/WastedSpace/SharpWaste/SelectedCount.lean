module

public import SquarePacking.WastedSpace.SharpWaste.AnchorCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting the selected pieces and paying for trims

We count marked initial pieces using their entire columns of
labels, then allow every replacement to be selected. This avoids
having to choose a measurable anchor as the packing varies.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

open Restart

def launches (ps : List Piece) (es : List Event) := ps ++ es.flatMap Event.replacements

private theorem replacement_count {D : System} {ps : List Piece} {es : List Event}
    {s : ℝ} (run : Schedule D s ps es) :
    (es.flatMap Event.replacements).length ≤ 3 * es.length := by
  induction run with
  | done => simp
  | step _ _ _ _ _ few _ ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

private theorem filter_count (ps : List Piece) (mark : Piece → Bool) (cost : Piece → ℝ)
    {b : ℝ} (nn : ∀ p ∈ ps, 0 ≤ cost p) (low : ∀ p ∈ ps, mark p = true → b ≤ cost p) :
    (ps.filter mark).length * b ≤ (ps.map cost).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have h := ih (fun q h => nn q (by simp [h])) (fun q h => low q (by simp [h]))
    cases eq : mark p with
    | false =>
      simp only [List.filter_cons, eq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      exact h.trans (le_add_of_nonneg_left (nn _ (by simp)))
    | true =>
      simp only [List.filter_cons, eq, ↓reduceIte, List.length_cons, Nat.cast_succ, add_mul,
        one_mul, List.map_cons, List.sum_cons]
      linarith only [h, low p (by simp) eq]

theorem selected_count :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ Real.pi / 8 →
      let tile := P.pinwheelCompletion
      let v := TransportDirection.vertical.sectionVelocity (capVelocity tile δ)
      ∀ {s a b : ℝ} (F : TransverseFlow v s), s ≤ -1 →
      ∀ {D : System} {ps : List Piece} {es : List Event},
      D.wall = F.sectionEquiv → D.cost = swept F (windowDensity tile) →
      fresh D s a b ps → s ≤ D.finish → Schedule D s ps es →
      ∀ {α e T η N : ℝ}, 0 < e → 0 < η → 0 < N → D.B = N * (e * D.U) →
      ∀ mark : Piece → Bool,
      (∀ p ∈ ps, mark p = true → ∃ z : Point, z.2 ∈ Icc s D.finish ∧ live D z.2 p ∧
        z.1 ∈ Icc (F.position z.2 p.left) (F.position z.2 p.right) ∧
        ShortFit tile δ (5 * D.U) α e z ∧
        ‖capField tile δ z‖ ∈ Icc ((η + 3 * α) * e) (T * e)) →
      ((launches ps es).filter mark).length * (e * D.U) ≤
        (C / η + 3 / N) * ((diskArea 200).toReal * P.waste) := by
  obtain ⟨J, pj, charge⟩ := anchor_charge
  refine ⟨4 * J / 3, by positivity, ?_⟩
  intro n L P hl δ hp hs tile v s a b F start D ps es wall cost first st run α e T η N
    pe ph pn budget mark anchors
  have pu := D.up
  let E := (diskArea 200).toReal * P.waste
  obtain ⟨ab, eq⟩ := reserve_chain first.1 st first.2.1 first.2.2
  obtain ⟨iw, mass⟩ := window_density_mass P hl
  have total : reserve D ps ≤ E := by
    rw [eq, cost]
    exact (swept_total F (continuous_hole_charge _ 200) iw
      (fun _ => ENNReal.toReal_nonneg) ab st).trans_eq mass
  have initial : (ps.filter mark).length * (e * D.U) ≤ 4 * J / 3 / η * E := by
    let k := fun p : Piece => D.cost p.left p.right p.born D.finish
    have nn (p) (hp : p ∈ ps) : 0 ≤ k p :=
      D.nn (first.2.1 p hp).1.le ((first.2.1 p hp).2.1.trans st)
    have low (p) (h : p ∈ ps) (m : mark p = true) : (3 * D.U / 4 * (η * e)) / J ≤ k p := by
      obtain ⟨z, ht, alive, hx, fit, band⟩ := anchors p h m
      have hw := live_width alive
      rw [width, wall] at hw
      change F.position z.2 p.right - F.position z.2 p.left ∈ _ at hw
      have c := charge P hl hp hs F start z ht hx (by linarith [hw.2]) fit band
      unfold k
      rw [cost, first.2.2 p h, div_le_iff₀ pj, mul_comm _ J]
      exact (mul_le_mul_of_nonneg_right hw.1 (by positivity)).trans c
    have bound := (filter_count ps mark k nn low).trans total
    rw [← mul_div_assoc, div_le_iff₀ pj] at bound
    rw [div_mul_eq_mul_div, le_div_iff₀ ph]
    linarith only [bound]
  have steps := run.account.1.trans total
  rw [budget] at steps
  have few : ((es.flatMap Event.replacements).filter mark).length ≤ 3 * es.length :=
    (List.length_filter_le ..).trans (replacement_count run)
  have k : (((es.flatMap Event.replacements).filter mark).length : ℝ) ≤ 3 * es.length := by
    exact_mod_cast few
  rw [launches, List.filter_append, List.length_append, Nat.cast_add, add_mul, add_mul]
  refine add_le_add initial ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ pn]
  linarith only [steps, mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ N * (e * D.U))]

/-- The discarded duration can include both end trims, or the whole
lifetime of a short piece touching a reset. -/
theorem trim_loss (ps : List Piece) {K H U e A : ℝ} (hk : 0 ≤ K) (hh : 0 ≤ H)
    (count : ps.length * (e * U) ≤ A) (cost : Piece → ℝ)
    (cap : ∀ p ∈ ps, cost p ≤ H * (3 * U) * (K * e)) :
    (ps.map cost).sum ≤ 3 * H * K * A := by
  have h : (ps.map cost).sum ≤ ps.length * (H * (3 * U) * (K * e)) := by
    clear count
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
      linarith only [cap p (by simp), ih (fun q h => cap q (by simp [h]))]
  linarith only [h, mul_le_mul_of_nonneg_left count (by positivity : 0 ≤ 3 * H * K)]

end SquarePacking.WastedSpace.SharpWaste
