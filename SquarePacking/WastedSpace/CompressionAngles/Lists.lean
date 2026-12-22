module

public import SquarePacking.WastedSpace.CompressionAngles.Populations
public import SquarePacking.WastedSpace.CompressionAngles.Square
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From signed-angle counts to short lists of inclinations -/

@[expose] public section
noncomputable section

open Filter

namespace SquarePacking.WastedSpace.CompressionAngles

open Staircase

private def tiltOf (θ : ℝ) := |(orientation θ).toReal| / 4

/-- Several signed angles may have the same inclination. Sum only over
the signed angles, where each tile has a unique representative. -/
private theorem covered {L : ℝ} {n : ℕ} {p : ℝ → ℝ} (P : Packing (Fin n) L L)
    (mass : ∀ θ, p θ ≤ ∑ i, if (P.tile i).angle = θ then (1 : ℝ) else 0) (S : Finset ℝ) :
    (outside P (S.image tiltOf) : ℝ) + ∑ θ ∈ S, p θ ≤ n := by
  have eq : (outside P (S.image tiltOf) : ℝ) =
      ∑ i, if (P.tile i).inclination ∉ S.image tiltOf then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [outside]
  have h := Finset.sum_le_sum (s := S) fun θ _ => mass θ
  rw [Finset.sum_comm] at h
  rw [eq]
  apply (add_le_add le_rfl h).trans
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : (P.tile i).angle ∈ S
      · have mem : (P.tile i).inclination ∈ S.image tiltOf := Finset.mem_image_of_mem tiltOf hi
        simp [hi, mem]
      · simp [hi]
        split <;> norm_num
    _ = _ := by simp

/-- The same packing realizes all three bounds, with nested lists. -/
def ShortLists {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L) (a b c : ℝ) : Prop :=
  ∃ A B C : Finset ℝ, A ⊆ B ∧ B ⊆ C ∧ A.card ≤ 1 ∧ B.card ≤ 2 ∧ C.card ≤ 3 ∧
    (outside P A : ℝ) ≤ a ∧ (outside P B : ℝ) ≤ b ∧ (outside P C : ℝ) ≤ c

theorem ShortLists.mono {L : ℝ} {n : ℕ} {P : Packing (Fin n) L L} {a b c x y z : ℝ}
    (h : ShortLists P a b c) (ax : a ≤ x) (by' : b ≤ y) (cz : c ≤ z) :
    ShortLists P x y z := by
  obtain ⟨A, B, C, ab, bc, ha, hb, hc, p, q, r⟩ := h
  exact ⟨A, B, C, ab, bc, ha, hb, hc, p.trans ax, q.trans by', r.trans cz⟩

theorem Scale.packing (s : Scale) {k : ℕ}
    (lo : 2 * (s.B : ℝ) ≤ k) (cap : (k : ℝ) ≤ s.q ^ 8) :
    ∃ (L : ℝ) (n : ℕ) (P : Packing (Fin n) L L), 0 ≤ L ∧ L < k ∧ P.UsesAtMost 4 ∧
      (k : ℝ) ^ 2 - n ≤ 17000 * s.q ^ 3 ∧
      ShortLists P (2 * s.q ^ 13) (50 * s.q ^ 9) (21000 * s.q ^ 6) := by
  classical
  obtain ⟨L, p, hl, lt, a, b, c, fit⟩ := s.square lo cap
  obtain ⟨n, P, count, ang, pop⟩ := Supplies.toPacking fit
  have bound : (n : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hn := P.waste_nonneg hl hl
    rw [Packing.waste, Fintype.card_fin] at hn
    linarith [pow_le_pow_left₀ hl lt.le 2]
  have two : s.two.card ≤ 2 := (Finset.card_insert_le ..).trans (by simp)
  have three : s.three.card ≤ 3 := (Finset.card_insert_le ..).trans
    (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (by simp)))
  have four : s.four.card ≤ 4 := (Finset.card_insert_le ..).trans
    (Nat.succ_le_succ ((Finset.card_insert_le ..).trans
      (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (by simp)))))
  refine ⟨L, n, P, hl, lt, ⟨s.four.image orientation, Finset.card_image_le.trans four,
    fun i => Finset.mem_image_of_mem orientation (ang i)⟩, by linarith only [count],
    ({0} : Finset ℝ).image tiltOf, s.two.image tiltOf, s.three.image tiltOf,
    Finset.image_mono tiltOf ?_, Finset.image_mono tiltOf ?_, Finset.card_image_le.trans (by simp),
    Finset.card_image_le.trans two, Finset.card_image_le.trans three, ?_, ?_, ?_⟩
  · intro θ h
    simp at h
    simp [h, Scale.two]
  · intro θ h
    simp [Scale.two, Scale.three] at h ⊢
    tauto
  · linarith only [covered P pop {0}, a, bound]
  · linarith only [covered P pop s.two, b, bound]
  · linarith only [covered P pop s.three, c, bound]

end SquarePacking.WastedSpace.CompressionAngles
