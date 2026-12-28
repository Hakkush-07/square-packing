module

public import SquarePacking.WastedSpace.FourAngles.Drift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Composing consecutive pairs above the same wall -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

/-- After n pairs the origin has moved two slots per pair and risen by d. -/
def endWidth (f : Frame) (W : ℝ) (n : ℕ) (d : ℝ) := W - 2 * n + f.t * d

def runCharge (f : Frame) (δ : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, (charge f δ (drift f i) + charge f δ (middle (drift f i) f.p))

/-- A prefix of n ordinary pairs. Given a packing above its final cut,
we can attach the prefix at any height at least H. -/
structure Run (f : Frame) (W H δ : ℝ) (n : ℕ) (d : ℝ) : Prop where
  rise : d ∈ Icc (3 / 2 * (n : ℝ) * f.m) (4 * (n : ℝ) * f.m)
  fits_height : d ≤ H
  width : endWidth f W n d ∈ window f δ (drift f n)
  extend : ∀ h loss : ℝ, H ≤ h →
    Fills f (endWidth f W n d) (h - d) (drift f n) loss →
    Fills f W h 0 (runCharge f δ n + loss)

namespace Run

variable {f : Frame} {W H δ d : ℝ} {n : ℕ}

theorem zero (w : W ∈ window f δ 0) (hp : 0 ≤ H) : Run f W H δ 0 0 := by
  refine ⟨by simp, hp, by simpa [endWidth] using w, ?_⟩
  intro h loss _ tail
  simpa [endWidth, runCharge] using tail

/-- Only the current headroom is needed to append the next pair. -/
theorem append (r : Run f W H δ n d) (tm : f.t * f.m = 1)
    (margin : δ ∈ Icc (100 * f.t) (1 / 100)) (small : drift f n ≤ 1 / 5)
    (room : 5 * f.m ≤ H - d) :
    ∃ D, Run f W H δ (n + 1) D := by
  obtain ⟨a,ha,w,pair⟩ := ordinary_pair tm margin (drift_nonneg f n) small r.width
  have eq : endWidth f W n d - 2 + f.t * a = endWidth f W (n + 1) (d + a) := by
    unfold endWidth
    rw [Nat.cast_succ]
    ring
  rw [eq, ← drift_succ] at w pair
  refine ⟨d+a, ?_, by linarith [ha.2, f.mlarge], w, ?_⟩
  · rw [Nat.cast_succ]
    constructor <;> linarith only [r.rise.1,r.rise.2,ha.1,ha.2]
  · intro h loss height tail
    have cost : runCharge f δ (n+1) + loss =
        runCharge f δ n + (charge f δ (drift f n) +
          charge f δ (middle (drift f n) f.p) + loss) := by
      rw [runCharge, Finset.sum_range_succ, add_assoc]
      rfl
    rw [cost]
    apply r.extend h _ height
    apply pair _ _ (by linarith only [room,height])
    rwa [sub_sub]

/-- Stop either at the prescribed index or when the next pair lacks headroom. -/
theorem greedy (tm : f.t * f.m = 1) (margin : δ ∈ Icc (100 * f.t) (1 / 100))
    (w : W ∈ window f δ 0) (hp : 0 ≤ H) (n : ℕ)
    (small : ∀ i < n, drift f i ≤ 1 / 5) :
    ∃ k ≤ n, ∃ d, Run f W H δ k d ∧ (k = n ∨ H - d < 5 * f.m) := by
  induction n with
  | zero => exact ⟨0,le_rfl,0,zero w hp,Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨k,hk,d,r,stop⟩ := ih (fun i hi => small i (Nat.lt_succ_of_lt hi))
    rcases lt_or_ge (H-d) (5 * f.m) with done | room
    · exact ⟨k,Nat.le_succ_of_le hk,d,r,Or.inr done⟩
    have eq := stop.resolve_right (not_lt_of_ge room)
    subst k
    obtain ⟨D,hr⟩ := r.append tm margin (small n (Nat.lt_succ_self _)) room
    exact ⟨n+1,le_rfl,D,hr,Or.inl rfl⟩

theorem of_height (tm : f.t * f.m = 1) (margin : δ ∈ Icc (100 * f.t) (1 / 100))
    (w : W ∈ window f δ 0) (n : ℕ) (small : ∀ i < n, drift f i ≤ 1 / 5)
    (height : 5 * (n : ℝ) * f.m ≤ H) : ∃ d, Run f W H δ n d := by
  have hp : 0 ≤ H := le_trans (by positivity) height
  obtain ⟨k,hk,d,r,stop⟩ := greedy tm margin w hp n small
  obtain eq | lt := hk.eq_or_lt
  · subst k
    exact ⟨d,r⟩
  · have a : (k : ℝ) + 1 ≤ n := by exact_mod_cast lt
    have b := mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℝ) f.m)
    have c := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) f.m)
    have short := stop.resolve_left lt.ne
    linarith only [b,c,height,short,r.rise.2]

end Run

end SquarePacking.WastedSpace.FourAngles
