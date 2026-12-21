module

public import SquarePacking.WastedSpace.TiltScales.Tails.Budget
public import SquarePacking.WastedSpace.TiltScales.Tails.Grid
import Mathlib.Tactic.Linarith

/-! # The exact orientation budget for simultaneous sharp tails

The angles may vary with the side. Each family uses one positive lower
constant for every target and every sufficiently large admissible side. -/

@[expose] public section
noncomputable section

open Filter Set

namespace SquarePacking.WastedSpace.Tails

/-- All thresholds must be met in the same packing. -/
def Away (B : Finset ℝ) (δ : ℝ) (m : ℕ) :=
  ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ L in atTop, δ ≤ integerDistance L →
    ∃ (n : ℕ) (P : Packing (Fin n) L L),
      P.waste ≤ C * cost L ∧ P.UsesAtMost m ∧ Sharp P B c

/-- Prescribe the number of tiles. The waste bound follows from the side. -/
def Extra (B : Finset ℝ) (D : ℝ) (m : ℕ) :=
  ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    ∃ P : Packing (Fin (k ^ 2 + 1)) (extraSide D k) (extraSide D k),
      P.UsesAtMost m ∧ Sharp P B c

variable {B : Finset ℝ} {δ D : ℝ} {m : ℕ}

/-- The normalized tail inequality in terms of the power in the paper. -/
theorem sharp_iff {n : ℕ} {L c : ℝ} (hl : 0 < L) (P : Packing (Fin n) L L) :
    Sharp P B c ↔ ∀ b ∈ B, c * L ^ (6 / 5 + 3 * b / 2 : ℝ) ≤ P.tiltTail (L ^ (-b)) := by
  have eq (b : ℝ) : cost L ^ 2 / threshold L b ^ (3 / 2 : ℝ) = L ^ (6 / 5 + 3 * b / 2 : ℝ) := by
    rw [cost,threshold,← Real.rpow_mul_natCast hl.le, ← Real.rpow_mul hl.le, ← Real.rpow_sub hl]
    congr 1
    push_cast
    ring
  unfold Sharp
  refine forall_congr' fun b => forall_congr' fun _ => ?_
  rw [← eq,← mul_div_assoc,div_le_iff₀ (Real.rpow_pos_of_pos (threshold_pos hl b) _)]
  rfl

theorem formula (B : Finset ℝ) :
    budget B = 1 + (({2 / 5, 1 / 5} : Finset ℝ) ∪ B ∪ B.image (· / 2)).card := by
  have e : levels B = ({2 / 5, 1 / 5} : Finset ℝ) ∪ B ∪ B.image (· / 2) := by
    unfold levels sources
    rw [Finset.image_insert]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      show (2 / 5 : ℝ) / 2 = 1 / 5 by norm_num]
    tauto
  rw [budget, e, Nat.add_comm]

private theorem larger {L : ℝ} {n : ℕ} {P : Packing (Fin n) L L} (h : P.UsesAtMost (budget B))
    (le : budget B ≤ m) : P.UsesAtMost m := by
  obtain ⟨S,b,s⟩ := h
  exact ⟨S,b.trans le,s⟩

theorem away_iff (valid : Valid B) (hd : 0 < δ) (hu : δ ≤ 1 / 2) :
    Away B δ m ↔ budget B ≤ m := by
  constructor
  · rintro ⟨C,hC,c,hc,h⟩
    obtain ⟨X,ready⟩ := eventually_atTop.1 (h.and (necessary valid hC hd hc))
    obtain ⟨k,hk⟩ := exists_nat_ge X
    obtain ⟨can,must⟩ := ready (k + 1 / 2) (by linarith)
    have dist : δ ≤ integerDistance ((k : ℝ) + 1 / 2) := by
      rw [integerDistance,abs_sub_round_eq_min,Int.fract_natCast_add,
        Int.fract_eq_self.mpr (by norm_num : (1 / 2 : ℝ) ∈ Ico 0 1)]
      exact hu.trans (by norm_num)
    obtain ⟨_,P,waste,angles,counts⟩ := can dist
    exact must P (.inl dist) waste counts angles
  · intro le
    obtain ⟨c,cp,h⟩ := all_sides valid
    refine ⟨1805,by norm_num,c,cp,?_⟩
    filter_upwards [h] with L ok
    intro _
    obtain ⟨n,P,waste,angles,counts⟩ := ok
    exact ⟨n,P,waste,larger angles le,counts⟩

theorem extra_iff (valid : Valid B) (hd : 2000 ≤ D) :
    Extra B D m ↔ budget B ≤ m := by
  constructor
  · rintro ⟨c,cp,h⟩
    have lower := necessary valid (show 0 < 2 * D by linarith) zero_lt_one cp
    obtain ⟨k,⟨P,angles,counts⟩,⟨side,_,loss⟩,must⟩ :=
      (h.and ((extra_area hd).and ((large_side hd).eventually lower))).exists
    exact must P side (by simpa only [Packing.waste,Fintype.card_fin,sq] using loss) counts angles
  · intro le
    obtain ⟨c,cp,h⟩ := prescribed valid (2 * D)
    refine ⟨c,cp,?_⟩
    filter_upwards [extra_area hd,(large_side hd).eventually h] with k area can
    obtain ⟨P,angles,counts⟩ := can (k ^ 2 + 1) area.2.1 area.2.2
    exact ⟨P,larger angles le,counts⟩

/-- With m ≥ 3 orientations the maximum is m − 2 targets. Equality
uniquely specifies the finite list of successive halvings. -/
theorem maximum (hm : 3 ≤ m) :
    Valid (chain (m - 2)) ∧ (chain (m - 2)).card = m - 2 ∧ budget (chain (m - 2)) = m ∧
    ∀ S, Valid S → budget S ≤ m → S.card ≤ m - 2 ∧
      (S.card = m - 2 → S = chain (m - 2)) := by
  refine ⟨chain_valid _,chain_card _,?_,?_⟩
  · rw [show m - 2 = m - 3 + 1 by omega, chain_budget]
    omega
  intro S h le
  obtain ⟨lb,eq⟩ := minimum h
  exact ⟨by omega, fun e => (eq (by omega)).trans (congrArg chain e)⟩

end SquarePacking.WastedSpace.Tails
