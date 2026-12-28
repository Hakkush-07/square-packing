module

public import SquarePacking.WastedSpace.ThreeAngles.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Stopping at the first crossing or at the top of the wall -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.ThreeAngles

open FourAngles (eta eta_pos repeats)

variable {F : Layout} {W H : ℝ}

/-- The normalized drift is 3/2 times the actual state of the cut. -/
def drift (F : Layout) (n : ℕ) := (n : ℝ) * (11/3*F.pos.p)
def count (F : Layout) := ⌈eta F.pos / (11/3*F.pos.p)⌉₊

theorem hit (F : Layout) :
    drift F (count F) ∈ Icc (eta F.pos) (eta F.pos + 4*F.pos.p) := by
  have p : 0 < 11/3*F.pos.p := by linarith [F.pos.pp]
  have a := (div_le_iff₀ p).mp (Nat.le_ceil (eta F.pos / (11/3*F.pos.p)))
  have b := (lt_div_iff₀ p).mp (sub_lt_iff_lt_add.mpr
    (Nat.ceil_lt_add_one (div_nonneg (eta_pos F.pos).le p.le)))
  unfold drift count
  exact ⟨a,by linarith only [b,F.pos.pp]⟩

theorem drift_cap (F : Layout) :
    drift F (count F) ≤ 2*eta F.pos := by
  linarith only [(hit F).2,F.scale.px,FourAngles.xi_le F.pos,eta_pos F.pos]

theorem count_pos (F : Layout) : 1 ≤ (count F : ℝ) := by
  have h : 0 < count F := Nat.ceil_pos.mpr
    (div_pos (eta_pos F.pos) (by linarith [F.pos.pp]))
  exact_mod_cast (show 1 ≤ count F from h)

theorem short_reset (F : Layout) : (repeats F.pos : ℝ) ≤ count F := by
  apply le_of_mul_le_mul_right _ F.pos.pp
  have e := FourAngles.Np F.pos
  have a := (hit F).1
  unfold drift at a
  unfold FourAngles.xi at e
  linarith only [a,e,eta_pos F.pos,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (eta_pos F.pos).le F.scale.tiny 2)
      (eta_pos F.pos).le]

theorem drift_range {n : ℕ} (hn : n ≤ 16 * count F) :
    2/3 * drift F n ∈ Icc 0 (30*eta F.pos) := by
  have h : (n : ℝ) ≤ 16 * (count F : ℝ) := by exact_mod_cast hn
  have a := drift_cap F
  unfold drift at *
  constructor
  · have p := F.pos.pp
    positivity
  · linarith only [a,mul_le_mul_of_nonneg_right h F.pos.pnn,eta_pos F.pos]

/-- Rise, final cut and a rule for prefixing this run to any continuation. -/
structure Run (F : Layout) (W H : ℝ) (n : ℕ) (d B : ℝ) : Prop where
  rise : d ∈ Icc (n * (F.pos.m : ℝ)) (2*n*F.pos.m)
  room : d ≤ H
  width : B ∈ window F (2/3 * drift F n)
  extend : ∀ loss, Fills F B (H-d) (2/3 * drift F n) loss →
    Fills F W H 0 (pairRate F*d + loss)

theorem run (w : W ∈ window F 0) (p : 0 ≤ H) (n : ℕ) (hn : n ≤ 16 * count F) :
    ∃ k ≤ n, ∃ d B, Run F W H k d B ∧ (k = n ∨ H-d < 4*F.pos.m) := by
  induction n with
  | zero =>
    refine ⟨0,le_rfl,0,W,⟨by simp,p,by simpa [drift] using w,?_⟩,Or.inl rfl⟩
    intro cost tail
    simpa [drift] using tail
  | succ n ih =>
    have nn := Nat.le_of_succ_le hn
    obtain ⟨k,hk,d,B,r,stop⟩ := ih nn
    rcases le_or_gt (4 * (F.pos.m : ℝ)) (H-d) with room | short
    · obtain rfl := stop.resolve_right (not_lt.mpr room)
      obtain ⟨a,ha,C,c,g⟩ := pair (drift_range nn).1 (drift_range nn).2 r.width
      have e : 2/3 * drift F k + 22/9*F.pos.p = 2/3 * drift F (k+1) := by
        unfold drift
        rw [Nat.cast_succ]
        ring
      rw [e] at c g
      refine ⟨_,le_rfl,d+a,C,⟨?_,by linarith [ha.2,F.pos.mlarge],c,?_⟩,Or.inl rfl⟩
      · rw [Nat.cast_succ]
        constructor <;> linarith only [ha.1,ha.2,r.rise.1,r.rise.2]
      · intro cost tail
        rw [mul_add,add_assoc]
        apply r.extend
        apply g _ _ room
        rwa [sub_sub]
    · exact ⟨k,Nat.le_succ_of_le hk,d,B,r,Or.inr short⟩

end SquarePacking.WastedSpace.ThreeAngles
