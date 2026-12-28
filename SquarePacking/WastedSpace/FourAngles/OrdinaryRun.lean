module

public import SquarePacking.WastedSpace.FourAngles.RunLoss
import Mathlib.Tactic.Linarith

/-! # Packing an ordinary run up to the first reset -/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.FourAngles

open Staircase

variable {f : Frame} {W H z : ℝ} {n : ℕ}

theorem Fills.weaken {a b : ℝ} (h : Fills f W H z a) (le : a ≤ b) : Fills f W H z b :=
  Fits.lower h (by linarith)

/-- A prefix of any prescribed length up to the switch. Its geometry is
independent of the total wall height once there is room for all the pairs. -/
theorem ordinary_prefix (tm : f.t * f.m = 1) (small : f.t ≤ 1 / 100000000)
    (w : W ∈ window f (slack f.t) 0) (hn : n ≤ firstReset f) :
    ∃ d, Run f W (5 * (n : ℝ) * f.m) (slack f.t) n d :=
  Run.of_height tm (slack_bounds f.ht small) w n
    (fun _ hi => (before_bounds small (hi.trans_le hn)).1) le_rfl

/-- When the wall ends before the switch, the same loss rate applies
up to the final piece, whose height is less than 5m. -/
theorem ordinary_until_reset (tm : f.t * f.m = 1) (small : f.t ≤ 1 / 100000000)
    (w : W ∈ window f (slack f.t) 0) (hp : 0 ≤ H) :
    ∃ n ≤ firstReset f, ∃ d, Run f W H (slack f.t) n d ∧
      (n = firstReset f ∨ H - d < 5 * f.m) ∧
      runCharge f (slack f.t) n ≤ (2 + 6 * eta f) * f.p * d := by
  obtain ⟨n,hn,D,r,stop⟩ := Run.greedy tm (slack_bounds f.ht small) w hp
    (firstReset f) (fun _ hi => (before_bounds small hi).1)
  exact ⟨n,hn,D,r,stop,r.loss_rate tm small w hn⟩

/-- The complete ordinary part of a cycle. The input to the reset consists
of the new width, the remaining height and the last drift. The cost is
charged against the actual rise of the run. -/
theorem ordinary_run (tm : f.t * f.m = 1) (small : f.t ≤ 1 / 100000000)
    (w : W ∈ window f (slack f.t) 0) :
    let J := firstReset f
    let v := drift f J
    ∃ d ∈ Icc (2 * (J : ℝ) * f.m - 4) (2 * (J : ℝ) * f.m + 10 * J + 4),
      endWidth f W J d ∈ window f (slack f.t) v ∧
      ∀ h loss : ℝ, 5 * J * f.m ≤ h →
        Fills f (endWidth f W J d) (h - d) v loss →
        Fills f W h 0 ((2 + 6 * eta f) * f.p * d + loss) := by
  obtain ⟨D,r⟩ := ordinary_prefix tm small w (le_refl (firstReset f))
  refine ⟨D,r.height_bounds tm w,r.width,?_⟩
  intro h loss height tail
  exact (r.extend h loss height tail).weaken (by linarith only [r.loss_rate tm small w le_rfl])

end SquarePacking.WastedSpace.FourAngles
