module

public import SquarePacking.WastedSpace.BelowInteger.Block
public import SquarePacking.WastedSpace.BelowInteger.BlockLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Concatenating negative-tilt blocks

Count a packed region by the difference of its two cut areas less
the accumulated loss. No intermediate boundary contributes twice.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.BelowInteger.Block

open Staircase

/-- A run starts at the straight line R + g₀ y and costs at most E.
The current cut is straight above B, ready for a new block there. -/
def Run (χ z R g₀ s g : ℝ) (B : ℕ) (E : ℝ) : Prop :=
  ∃ X C, Rising X s g B ∧ Profile X s g B C (g - g₀) ∧
    (∀ y, R + g₀ * y ≤ X y) ∧
    Fits univ (region χ z (fun y => R + g₀ * y) X)
      (value χ z s g + C - value χ z R g₀ - E)

variable {χ z R g₀ s g E : ℝ} {B M P : ℕ}

theorem Run.first (χ z R : ℝ) (hg : 0 < g) (B : ℕ) : Run χ z R g R g B 0 := by
  refine ⟨_,0,Rising.first R hg B,by simpa using Profile.first R g B,fun _ => le_rfl,?_⟩
  apply (Fits.grid (A := univ) (mem_univ _) 0 0).mono
  · rintro p ⟨l,r,_⟩
    simp at r
    linarith
  simp

private theorem join {X Y : ℝ → ℝ} {U V : ℝ}
    (before : Fits univ (region χ z (fun y => R + g₀ * y) X) U)
    (after : Fits univ (region χ z X Y) V)
    (lo : ∀ y, R + g₀ * y ≤ X y) (hi : ∀ y, X y ≤ Y y) :
    Fits univ (region χ z (fun y => R + g₀ * y) Y) (U + V) := by
  apply before.add after
  · exact fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans_le (hi _)⟩
  · exact fun _ h => ⟨h.1,h.2.1,(lo _).trans_lt h.2.2.1,h.2.2.2⟩
  exact fun _ a b => a.2.2.2.not_ge b.2.2.1.le

private theorem advance_ge (hz : 0 < z) (hg : 0 < g) (hd : 0 < d z g)
    (X : ℝ → ℝ) (B P : ℕ) (y : ℝ) : X y ≤ ordinary X z g B P y := by
  have fee := hg.trans_le (pad_ge hz hg hd)
  have extra := mul_nonneg (bend_pos hz hg hd).le (le_max_right (y - B) 0)
  unfold ordinary
  linarith only [extra,fee,Nat.cast_nonneg (α := ℝ) P]

theorem Run.next (h : Run χ z R g₀ s g B E) (hz : 0 < z) (hg : 0 < g)
    (hd : 0 < d z g) (hn : 0 < d z (g + κ z g)) (roof : required z g M B ≤ χ + z * s)
    (P : ℕ) {B' : ℕ} (le : B ≤ B') :
    Run χ z R g₀ (advance s z g B P) (g + κ z g) B' (E + loss χ z s g M B P) := by
  obtain ⟨X,C,cut,shape,base,pack⟩ := h
  have p := bend_pos hz hg hd
  have step := advance_ge hz hg hd X B P
  have body := pack_ordinary hz hg hd cut roof P (mem_univ _) (mem_univ _)
  have change := (ordinary_loss hz hd hn χ s M B P).1
  refine ⟨_,C + κ z g * (B : ℝ) ^ 2 / 2,cut.next p le P,?_,fun y => (base y).trans (step y),?_⟩
  · rw [show g + κ z g - g₀ = g - g₀ + κ z g by ring]
    exact (shape.next p P).raise (Nat.cast_le.mpr le)
  exact (join pack body base step).lower (by linarith only [change])

/-- The final block can be empty. The resulting profile retains the
two opposite bends and their exact contribution to area. -/
theorem Run.last (h : Run χ z R g₀ s g B E) (hz : 0 < z) (hg : 0 < g)
    (hd : 0 < d z g) (roof : required z g M B ≤ χ + z * s)
    (short : (B : ℝ) + duration z g P ≤ M) :
    let t := stop s z g P
    let Y := height χ z t g
    ∃ X C, Profile X t g Y C (g - g₀ + 2 * κ z g) ∧
      (∀ y, R + g₀ * y ≤ X y) ∧
      Fits univ (region χ z (fun y => R + g₀ * y) X)
        (value χ z t g + C - value χ z R g₀ - (E + lastLoss χ z s g M B P)) := by
  obtain ⟨X,C,cut,shape,base,pack⟩ := h
  have step (y : ℝ) : X y ≤ clipped X z g B P y := by
    apply le_min (advance_ge hz hg hd X B P y)
    have fee := hg.trans_le (pad_ge hz hg hd)
    linarith only [fee,mul_nonneg (Nat.cast_nonneg P) (pitch_pos g).le]
  have body := pack_clipped hz hg hd cut roof P (mem_univ _) (mem_univ _)
  have change := clipped_loss hz hg hd χ s M B P
  refine ⟨_,_,(shape.last hz hg hd P).raise (stop_height hz hg hd roof short),
    fun y => (base y).trans (step y),?_⟩
  exact (join pack body base step).lower (by linarith only [change])

end SquarePacking.WastedSpace.BelowInteger.Block
