module

public import SquarePacking.WastedSpace.ThreeAngles.Loss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The fixed increment and the loss of an ordinary pair -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.ThreeAngles

open Staircase
open FourAngles (eta budget remaining eta_pos)

variable {F : Layout} {W u : ℝ}

theorem ordinary (left : Bool) (lo : 0 ≤ u) (hi : u ≤ 1 / 4)
    (w : W ∈ window F (Layer.input left u)) :
    ∃ d ∈ Icc ((F.pos.m : ℝ)/2) (F.pos.m : ℝ),
      2/3*F.pos.m - 2*F.pos.m*F.pos.p ≤ d ∧
      W - 1 + F.neg.t*d ∈ window F (Layer.input left u + Layer.change left F.pos.p) ∧
      ∀ H loss : ℝ, 3*F.pos.m ≤ H →
        Fills F (W - 1 + F.neg.t*d) (H-d) (Layer.input left u + Layer.change left F.pos.p) loss →
        Fills F W H (Layer.input left u) (charge F left u + loss) := by
  obtain ⟨l,rfl,rfl,hl⟩ := Layer.schedule left lo hi w
  refine ⟨l.rise,hl.rise_bounds,by linarith only [(abs_le.mp hl.deviation).1],hl.next_width,?_⟩
  intro H loss height tail
  have t : Fits (angles F : Set ℝ)
      (remaining F.neg.t (W-1+F.neg.t*l.rise) (H-l.rise) (l.outgoing * ·))
      (budget F.pos.m F.neg.t F.pos.s (W-1+F.neg.t*l.rise) (H-l.rise) l.next - loss) := tail
  change Fits _ _ (budget F.pos.m F.neg.t F.pos.s W H l.v - (charge F l.left l.u + loss))
  apply (l.advance hl.bounds ⟨by linarith [hl.wide.1,F.pos.mlarge],
    by linarith [hl.wide.2,F.pos.mlarge]⟩ hl.level_range height t).lower
  rw [show l.level + l.outgoing = l.rise from rfl]
  linarith only [hl.loss H]

def pairRate (F : Layout) := (8/3 + 3000*eta F.pos)*F.pos.p

theorem pairRate_pos (F : Layout) : 0 < pairRate F := by
  have a := eta_pos F.pos
  have b := F.pos.pp
  unfold pairRate
  positivity

theorem pair_cost {d : ℝ} (hi : u ≤ 30 * eta F.pos)
    (hd : (F.pos.m : ℝ) ≤ d) (ht : 4 / 3 * F.pos.m - 4 * F.pos.m * F.pos.p ≤ d) :
    charge F false u + charge F true (u+2*F.pos.p) ≤ pairRate F * d := by
  have a := mul_nonneg (Nat.cast_nonneg (α := ℝ) F.pos.m) F.pos.pnn
  have b := mul_le_mul_of_nonneg_left hi a
  have c := mul_le_mul_of_nonneg_left (FourAngles.p_le_eta F.pos) a
  have e := mul_le_mul_of_nonneg_right hd (mul_pos F.pos.pp (eta_pos F.pos)).le
  simp only [charge,price,Bool.false_eq_true,↓reduceIte,pairRate]
  linarith only [b,c,e,F.mass,mul_le_mul_of_nonneg_right ht F.pos.pnn]

/-- The right cut changes by 2/3 + 2p and the left by −2/3 + 4p/9.
The net displacement is independent of the incoming cut. -/
theorem pair (lo : 0 ≤ u) (hi : u ≤ 30 * eta F.pos) (w : W ∈ window F u) :
    ∃ d ∈ Icc (F.pos.m : ℝ) (2*F.pos.m), ∃ B ∈ window F (u+22/9*F.pos.p),
      ∀ H loss : ℝ, 4*F.pos.m ≤ H →
        Fills F B (H-d) (u+22/9*F.pos.p) loss →
        Fills F W H u (pairRate F*d + loss) := by
  have z : Layer.input false u = u := by simp [Layer.input]
  have small : u+2*F.pos.p ≤ 1/4 := by linarith [F.scale.tiny,F.pos.psmall]
  obtain ⟨a,ha,ta,wa,right⟩ := ordinary false lo
    (by linarith [F.pos.pp] : u ≤ 1/4) (F := F) (W := W) (by rwa [z])
  have mid : Layer.input false u + Layer.change false F.pos.p =
      Layer.input true (u+2*F.pos.p) := by simp [Layer.input,Layer.change]; ring
  rw [mid] at wa right
  rw [z] at right
  obtain ⟨b,hb,tb,wb,left⟩ := ordinary true (by linarith [F.pos.pp]) small wa
  have e : Layer.input true (u+2*F.pos.p) + Layer.change true F.pos.p =
      u+22/9*F.pos.p := by simp [Layer.input,Layer.change]; ring
  rw [e] at wb left
  have d : (F.pos.m : ℝ) ≤ a+b := by linarith only [ha.1,hb.1]
  refine ⟨a+b,⟨d,by linarith [ha.2,hb.2]⟩,_,wb,?_⟩
  intro H loss height tail
  have t := left (H-a) loss (by linarith [ha.2]) (by rwa [sub_sub])
  apply (right H _ (by linarith [F.pos.mlarge]) t).weaken
  linarith only [pair_cost hi d (by linarith only [ta,tb])]

end SquarePacking.WastedSpace.ThreeAngles
