module

public import SquarePacking.WastedSpace.TiltScales.Tails.Angles
public import SquarePacking.WastedSpace.Staircase.TailBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Packing several prescribed bands into one integer core -/

@[expose] public section
noncomputable section

open Filter Set

namespace SquarePacking.WastedSpace.Tails

open Staircase

variable {A : Set ℝ} {B H k : ℕ} {x w : ℝ}

/-- Charge the stack count to its signed angle. The other tilt is exactly
the one assigned to the next exponent, including after reflection. -/
theorem patch (hw : 4000000 ≤ w) (xp : 0 < |x|) (xs : Real.sqrt |x| ≤ 1 / 2000)
    (big : 1 ≤ w * Real.sqrt |x|) (zero : 0 ∈ A) (one : x ∈ A) (two : turn x ∈ A) :
    ∃ B H : ℕ, (B : ℝ) ≤ w ^ 5 / 2 ∧ (H : ℝ) ≤ w ^ 5 / 2 ∧
      Supplies A (box B H) (B * (H : ℝ) - 4000 * w ^ 3)
        (atAngle x (w ^ 6 / (6 * Real.sqrt |x| ^ 3))) := by
  obtain ⟨B,H,b,h,s⟩ := directed_tail_band hw (Real.sqrt_pos.mpr xp) xs big
  rw [Real.sq_sqrt xp.le] at s
  refine ⟨B,H,b,h,?_⟩
  unfold turn at two
  split at two
  next hx =>
    rw [abs_of_nonneg hx] at s ⊢
    obtain ⟨n,f,hn,ha,hu,hd,hc⟩ := s
    refine ⟨n,f,hn,fun i => ?_,hu,hd,hc⟩
    rcases Set.mem_insert_iff.mp (ha i) with e | h'
    · rwa [e]
    rcases Set.mem_insert_iff.mp h' with e | e
    · rwa [e]
    rw [Set.mem_singleton_iff.mp e]
    exact two
  next hx =>
    have r := s.reflect (A' := A) (by
      intro y hy
      rw [abs_of_neg (not_le.mp hx)] at hy
      simp only [mem_insert_iff, mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · simpa using zero
      · simpa using one
      · rw [neg_neg]; exact two)
    rwa [show -|x| = x by rw [abs_of_neg (not_le.mp hx), neg_neg]] at r

/-- Fill the part of the vertical strip above the patch with a grid. -/
private theorem strip {b : ℝ} {p : ℝ → ℝ}
    (a : Supplies A (box B H) b p) (zero : 0 ∈ A) (hk : H ≤ k) :
    Supplies A (box B k) (b + B * ((k : ℝ) - H)) p := by
  have h : (H : ℝ) ≤ k := by exact_mod_cast hk
  let U := {z | z ∈ box B k ∧ (H : ℝ) < z.2}
  have up : ∀ z ∈ box B (↑(k - H)), (0 + z.1, H + z.2) ∈ U := by
    rintro z ⟨l,r,s,t⟩
    rw [Nat.cast_sub hk] at t
    simp only [U, mem_ofPred_eq, zero_add]
    exact ⟨⟨l,r,by positivity,by linarith⟩,by linarith⟩
  have g : Supplies A U (B * ((k : ℝ) - H)) 0 := by
    have g := Supplies.move (Fits.grid zero B (k - H)) 0 H up
    rwa [Nat.cast_sub hk] at g
  have full := a.add g (T := box B k) (by
    rintro z ⟨l,r,s,t⟩
    exact ⟨l,r,s,t.trans_le h⟩) (fun _ h => h.1) (fun _ u v => (not_lt_of_ge u.2.2.2.le) v.2)
  rwa [add_zero] at full

private theorem beside {p q : ℝ → ℝ} {b d : ℝ} {M : ℕ}
    (a : Supplies A (box M k) b p) (g : Supplies A (box B k) d q) :
    Supplies A (box ((M : ℝ) + B) k) (b + d) (p + q) := by
  let U := {z | z ∈ box ((M : ℝ) + B) k ∧ (M : ℝ) < z.1}
  have side : ∀ z ∈ box B k, (M + z.1, 0 + z.2) ∈ U := by
    rintro z ⟨l,r,s,t⟩
    simp only [U, mem_ofPred_eq, zero_add]
    exact ⟨⟨by positivity,by linarith,s,t⟩,by linarith⟩
  apply a.add (g.move M 0 side) _ (fun _ h => h.1)
  · exact fun _ u v => (not_lt_of_ge u.2.1.le) v.2
  rintro z ⟨l,r,s,t⟩
  exact ⟨l,by linarith [Nat.cast_nonneg (α := ℝ) B],s,t⟩

theorem fill {S : Finset ℝ} {f count : ℝ → ℝ} {size loss : ℝ}
    (zero : 0 ∈ A) (pos : 0 ≤ size)
    (bands : ∀ b ∈ S, 0 ≤ count b ∧ ∃ B H : ℕ, (B : ℝ) ≤ size ∧ H ≤ k ∧
      Supplies A (box B H) (B * (H : ℝ) - loss) (atAngle (f b) (count b)))
    {M : ℕ} (wide : S.card * size ≤ M) :
    ∃ p, Supplies A (box M k) (M * (k : ℝ) - S.card * loss) p ∧
      (∀ x, 0 ≤ p x) ∧ ∀ b ∈ S, count b ≤ p (f b) := by
  induction S using Finset.induction_on generalizing M with
  | empty =>
    refine ⟨0,?_,fun _ => le_rfl,by simp⟩
    simpa using (show Supplies A (box M k) (M * (k : ℝ)) 0 from Fits.grid zero M k)
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one] at wide ⊢
    obtain ⟨ca,B,H,bw,hk,s⟩ := bands a (Finset.mem_insert_self ..)
    have le : B ≤ M := by
      have : (B : ℝ) ≤ M := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card) pos]
      exact_mod_cast this
    obtain ⟨p,u,pn,pc⟩ := ih (fun _ h => bands _ (Finset.mem_insert_of_mem h))
      (M := M - B) (by rw [Nat.cast_sub le]; linarith)
    have two := beside u (strip s zero hk)
    rw [Nat.cast_sub le, sub_add_cancel] at two
    refine ⟨_,two.lower (by linarith) le_rfl,?_,?_⟩
    · intro x
      simp only [Pi.add_apply, atAngle]
      split <;> linarith [pn x]
    intro b hb
    simp only [Pi.add_apply, atAngle]
    rcases Finset.mem_insert.mp hb with rfl | hb
    · rw [ite_eq_left rfl]; linarith [pn (f b)]
    split <;> linarith [pc b hb]

end SquarePacking.WastedSpace.Tails
