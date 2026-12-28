module

public import SquarePacking.WastedSpace.ThreeAngles.Close
public import SquarePacking.WastedSpace.ThreeAngles.Run
import Mathlib.Tactic.Linarith

/-! # Cost of restoring the cut after each full run -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.ThreeAngles

open FourAngles (eta eta_pos repeats)

variable {F : Layout} {W H : ℝ}

theorem reset_run (w : W ∈ window F (2 / 3 * drift F (count F)))
    (height : 10 * (count F : ℝ) * F.pos.m ≤ H) :
    ∃ d ∈ Icc 0 H, ∃ B ∈ window F 0, ∀ cost,
      Fills F B (H - d) 0 cost →
      Fills F W H (2/3*drift F (count F)) (180 * F.pos.m * eta F.pos ^ 2 + cost) := by
  have a := mul_le_mul_of_nonneg_right (short_reset F) (Nat.cast_nonneg (α := ℝ) F.pos.m)
  have b := mul_le_mul_of_nonneg_right (FourAngles.N_one F.pos)
    (Nat.cast_nonneg (α := ℝ) F.pos.m)
  have hv := And.intro (hit F).1 (drift_cap F)
  obtain ⟨d,hd,A,e,entering⟩ := enter hv w (by linarith [F.pos.mlarge] : 2*F.pos.m ≤ H)
  obtain ⟨r,hr,B,q,train⟩ := reset_train hv e (le_refl (repeats F.pos))
    (by linarith [hd.2,F.pos.mlarge] : (4*(repeats F.pos : ℝ)+4)*F.pos.m ≤ H-d)
  rw [destination,ite_eq_left rfl] at q
  have left : (F.pos.m : ℝ) ≤ H-d-r := by linarith [hd.2,hr.2,F.pos.mlarge]
  refine ⟨d+r,⟨by linarith [hd.1,hr.1],by linarith [F.pos.mlarge]⟩,B,q,?_⟩
  intro cost tail
  rw [← sub_sub] at tail
  have top := close_cap hv (by linarith [(hit F).2,F.pos.pp]) q left tail
  exact (entering _ (train _ top)).weaken (by linarith only [F.scale.reset_cost])

def rate (F : Layout) := (8/3 + 3800 * eta F.pos) * F.pos.p

theorem rate_le (F : Layout) : pairRate F ≤ rate F := by
  unfold rate pairRate
  exact mul_le_mul_of_nonneg_right (by linarith [eta_pos F.pos]) F.pos.pnn

theorem rate_pos (F : Layout) : 0 < rate F := (pairRate_pos F).trans_le (rate_le F)

theorem cycle (w : W ∈ window F 0) (height : 12 * (count F : ℝ) * F.pos.m ≤ H) :
    ∃ d ∈ Icc (F.pos.m : ℝ) H, ∃ B ∈ window F 0, ∀ cost,
      Fills F B (H-d) 0 cost → Fills F W H 0 (rate F*d + cost) := by
  have m := Nat.cast_nonneg (α := ℝ) F.pos.m
  have jm := mul_le_mul_of_nonneg_right (count_pos F) m
  obtain ⟨k,hk,d,C,u,stop⟩ := run w (by linarith) (count F) (by omega)
  have b := mul_le_mul_of_nonneg_right
    (show (k : ℝ) ≤ count F by exact_mod_cast hk) m
  have room : 10 * (count F : ℝ)*F.pos.m ≤ H-d := by linarith only [b,height,u.rise.2]
  have e := stop.resolve_right (by linarith only [room,jm,m])
  subst k
  obtain ⟨r,hr,B,bw,back⟩ := reset_run u.width room
  refine ⟨d+r,⟨by linarith [hr.1,u.rise.1],by linarith [hr.2]⟩,B,bw,?_⟩
  intro cost tail
  rw [← sub_sub] at tail
  have p := u.extend _ (back _ tail)
  have h := (hit F).1
  unfold drift at h
  have c : (F.pos.m : ℝ)*eta F.pos ≤ 4*F.pos.p*d := by
    linarith only [mul_le_mul_of_nonneg_right h m,
      mul_le_mul_of_nonneg_left u.rise.1 F.pos.pnn,
      mul_nonneg F.pos.pnn (mul_nonneg (Nat.cast_nonneg (α := ℝ) (count F)) m)]
  have g := mul_nonneg (rate_pos F).le hr.1
  apply p.weaken
  unfold rate at g ⊢
  unfold pairRate
  linarith only [g,mul_le_mul_of_nonneg_right c (eta_pos F.pos).le,
    mul_nonneg m (sq_nonneg (eta F.pos))]

end SquarePacking.WastedSpace.ThreeAngles
